/-
  Companions.PoolOracle
    Permissionless on-chain DEX pool oracle (ROADM-001, no price keys).
    Reads Raydium AMM v4 / CPMM / CLMM, Orca Whirlpool, PumpSwap, and Meteora DAMM v2
    directly on chain, verifies owners / discriminators / vaults / frozen state / PumpSwap
    global halt, computes exact integer prices matching oracle-keeper/src/lean/price/pools.ts
    to the last digit, aggregates 1..3 pools with dead-pool exclusion and revival cooldown,
    takes a multi-slot median over spaced standalone-tx observations, applies the PushFeed
    rate limiter (max 10% / 150 slots), and computes on-chain depth and OI cap (including
    CLMM / Whirlpool tick-array walks in UpdateDepth).

    Instructions (1-byte opcode):
      0 InitFeed    - create a PoolFeed with 1..3 immutable pools + optional SOL/USD pool
      1 Crank       - permissionless standalone-tx sample, multi-slot median, rate limit & fast depth
      2 ReadOne     - stateless single-pool read (shares exact readPoolCore; logs price, depth, fee, dead)
      3 UpdateDepth - deep CLMM / Whirlpool tick-array depth walk (±25% band) updating 1h min depth & cap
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
def PO_VERSION : UInt8  := 1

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

def POOLS_MAX       : UInt64 := 3
def RING_SIZE       : UInt64 := 7
def BUCKETS_MAX     : UInt64 := 12
def BUCKET_SECS     : UInt64 := 300
def REVIVE_SLOTS    : UInt64 := 300
def LIM_BPS         : UInt64 := 1_000
def LIM_SLOTS       : UInt64 := 150
def LIM_DIV         : UInt64 := 1_500
def LIM_FIRST_MIN   : UInt64 := 10_000
def LIM_LEAST       : UInt64 := 10
def CAP_MAX_USD     : UInt64 := 20_000
def DEPTH_NUM       : UInt64 := 11
def FULL_FEE_BP     : UInt64 := 25
def BAND_SQRT_NUM   : UInt64 := 11_180_339_887
def BAND_SQRT_DEN   : UInt64 := 10_000_000_000
def BAND_STEPS      : UInt64 := 2_232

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
    FeedOff.poolFeeBp + 24 ≤ FeedOff.size ∧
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

def countedDepthU (numCfg d0 d1 d2 : UInt64) : UInt64 :=
  if numCfg == 1 then d0
  else if numCfg == 2 then d0 + d1
  else if numCfg == 3 then
    let m12 := if d1 >= d2 then d1 else d2
    let mx  := if d0 >= m12 then d0 else m12
    d0 + d1 + d2 - mx
  else 0

def capOfUsdU (depthUsd feeBp : UInt64) : UInt64 :=
  let eff := if feeBp <= FULL_FEE_BP then feeBp else FULL_FEE_BP
  let raw := (DEPTH_NUM * eff * depthUsd) / (FULL_FEE_BP * BPS_DEN)
  if raw <= CAP_MAX_USD then raw else CAP_MAX_USD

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

@[noinline] def isTokenProgram (p : Ptr) : SolanaM Bool := do
  if (← keyEq4 p 0x93a165d7e1f6dd06 0xac79ebce46e1cbd9 0x91375b5fed85b41c 0xa900ff7e85f58c3a) then return true
  keyEq4 p 0xde8f75eee1f6dd06 0xdacd6ce4bc5d4218 0x270db9834dfc1ab6 0xfc8ba1d828f9bdfe

@[noinline] def isComputeBudget (p : Ptr) : SolanaM Bool :=
  keyEq4 p 0x321721e56f460603 0xe79bc372baadecff 0x6b12f7c5bbe58cbc 0x000000403a9b432c

@[noinline] def isSysvarIx (p : Ptr) : SolanaM Bool :=
  keyEq4 p 0x66d17b1817d5a706 0xc0c2fd5504d4da35 0xa57556218fc624c1 0x000000085fcbbadb

@[noinline] def isPumpGlobal (p : Ptr) : SolanaM Bool :=
  keyEq4 p 0xaa551ffe44a60b89 0xd314ecd2d21cf119 0xf7eeea4b0a6e3b23 0xd670e1218e85692b

/-! ### Exact 384-Bit (6 × UInt64) Stack Arithmetic (`u384`, 48 bytes) -/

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

@[noinline] def u384MulU64 (p : Ptr) (m : UInt64) : SolanaM Unit := do
  let w0 ← loadU64 p 0;  let (h0, l0) := mul64Wide w0 m; storeU64 p 0 l0
  let w1 ← loadU64 p 8;  let (h1, l1) := mul64Wide w1 m; let s1 := l1 + h0; storeU64 p 8 s1;  let c1 := h1 + (if s1 < l1 then 1 else 0)
  let w2 ← loadU64 p 16; let (h2, l2) := mul64Wide w2 m; let s2 := l2 + c1; storeU64 p 16 s2; let c2 := h2 + (if s2 < l2 then 1 else 0)
  let w3 ← loadU64 p 24; let (h3, l3) := mul64Wide w3 m; let s3 := l3 + c2; storeU64 p 24 s3; let c3 := h3 + (if s3 < l3 then 1 else 0)
  let w4 ← loadU64 p 32; let (h4, l4) := mul64Wide w4 m; let s4 := l4 + c3; storeU64 p 32 s4; let c4 := h4 + (if s4 < l4 then 1 else 0)
  let w5 ← loadU64 p 40; let (h5, l5) := mul64Wide w5 m; let s5 := l5 + c4; storeU64 p 40 s5; let c5 := h5 + (if s5 < l5 then 1 else 0)
  SolanaM.require (c5 == 0) POErr.priceOverflow

@[noinline] def u384MulPow10 (p : Ptr) (e : UInt64) : SolanaM Unit := do
  if e == 0 then return ()
  else if e <= 18 then
    u384MulU64 p (OldOracle.pow10Loop 1 e)
  else
    SolanaM.require (e <= 36) POErr.priceOverflow
    u384MulU64 p 1_000_000_000_000_000_000
    u384MulU64 p (OldOracle.pow10Loop 1 (e - 18))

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

def shlLoop (p : Ptr) (steps : UInt64) : SolanaM Unit := do
  if h : steps == 0 then return ()
  else
    let c ← u384Shl1 p
    SolanaM.require (c == 0) POErr.priceOverflow
    shlLoop p (steps - 1)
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

@[noinline] def u384DivQuo (num den dSh : Ptr) (bn bd : UInt64) : SolanaM UInt64 := do
  if bn < bd then return 0
  let shift := bn - bd
  SolanaM.require (shift < 64 && bd + shift <= 384) POErr.priceOverflow
  u384Copy dSh den
  shlLoop dSh shift
  divStepLoop num dSh (shift + 1) 0

@[noinline] def u384DivRoundToU64 (num den : Ptr) : SolanaM UInt64 := do
  let dSh ← stackAlloc 48
  let bd ← u384BitLen den
  SolanaM.require (bd != 0) POErr.priceOverflow
  let bn ← u384BitLen num
  if bn == 0 then return 0
  let q ← u384DivQuo num den dSh bn bd
  let carry ← u384Shl1 num
  if carry != 0 then
    SolanaM.require (q != 0xFFFFFFFFFFFFFFFF) POErr.priceOverflow
    return q + 1
  let ge ← u384Ge num den
  if ge then
    SolanaM.require (q != 0xFFFFFFFFFFFFFFFF) POErr.priceOverflow
    return q + 1
  return q

/-! ### Exact Single-Pool Reader (All 6 DEX Kinds) -/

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
  def metaFlags  : UInt64 := 208 -- bit0=hasDec, bit1=off, bit2=isCurve
  def size       : UInt64 := 216
end RScr

@[noinline] def readVault (v : AccountView) (expKey expMint : Ptr) : SolanaM (UInt64 × Bool) := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr v) expKey) POErr.badVault
  SolanaM.require (← isTokenProgram (AccountView.ownerPtr v)) POErr.badVault
  SolanaM.require ((← AccountView.dataLen v) >= 165) POErr.badVault
  let d := AccountView.dataPtr v
  SolanaM.require (← pubkeyEq d expMint) POErr.badVault
  let amt ← loadU64 d 64
  let frozen := (← loadU8 d 108) == 2
  return (amt, frozen)

@[noinline] def finishPrice (num den : Ptr) (decNum decDen : UInt64) (cfg : Ptr) : SolanaM UInt64 := do
  let unitExpNeg := (← loadU8 cfg RScr.unitExpNeg).toUInt64
  let usesSol := (← loadU8 cfg RScr.quoteIsSol) != 0
  let posExp := decNum + unitExpNeg
  let negExp := decDen + (if usesSol then 12 else 0)
  if usesSol then
    let solPx ← loadU64 cfg RScr.solPxE12
    SolanaM.require (solPx > 0) POErr.badSolPool
    u384MulU64 num solPx
  if posExp >= negExp then
    u384MulPow10 num (posExp - negExp)
  else
    u384MulPow10 den (negExp - posExp)
  let px ← u384DivRoundToU64 num den
  SolanaM.require (px > 0 && px <= MAX_PRICE) POErr.priceOverflow
  return px

@[noinline] def computeDepthUsd (baseAmt quoteAmt px : UInt64) (cfg : Ptr) : SolanaM UInt64 := do
  if baseAmt == 0 || quoteAmt == 0 || px == 0 then return 0
  let baseDec := (← loadU8 cfg RScr.baseDec).toUInt64
  let quoteDec := (← loadU8 cfg RScr.quoteDec).toUInt64
  let unitExpNeg := (← loadU8 cfg RScr.unitExpNeg).toUInt64
  let usesSol := (← loadU8 cfg RScr.quoteIsSol) != 0
  let n1 ← stackAlloc 48; let d1 ← stackAlloc 48
  u384SetU64 n1 baseAmt; u384MulU64 n1 px
  u384SetU64 d1 1; u384MulPow10 d1 (baseDec + unitExpNeg)
  let baseUsd ← u384DivRoundToU64 n1 d1
  let n2 ← stackAlloc 48; let d2 ← stackAlloc 48
  u384SetU64 n2 quoteAmt
  if usesSol then
    u384MulU64 n2 (← loadU64 cfg RScr.solPxE12)
    u384SetU64 d2 1; u384MulPow10 d2 (quoteDec + 12)
  else
    u384SetU64 d2 1; u384MulPow10 d2 quoteDec
  let quoteUsd ← u384DivRoundToU64 n2 d2
  let sm := if baseUsd <= quoteUsd then baseUsd else quoteUsd
  return sm + sm

@[noinline] def clDivCap (num den : Ptr) (cap maxDiff : UInt64) : SolanaM UInt64 := do
  let bn ← u384BitLen num
  let bd ← u384BitLen den
  if bd == 0 then return cap
  if bn >= bd + maxDiff then return cap
  let est ← u384DivRoundToU64 num den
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
    u384MulU64 sBuf num
    let lLo ← loadU64 sBuf 0; let lHi ← loadU64 sBuf 8; let l2 ← loadU64 sBuf 16
    let qHi := if l2 == 0 then lHi / 1_000_000 else div128 l2 lHi 1_000_000
    let rHi := (lHi - qHi * 1_000_000) % 1_000_000
    let qLo := div128 rHi lLo 1_000_000
    storeU64 lPtr 0 qLo; storeU64 lPtr 8 qHi

/-- Decode DEX-specific layout metadata into `cfg` (`RScr.*`). -/
@[noinline] def decodeDexLayout (pool aux : AccountView) (cfg : Ptr) : SolanaM Unit := do
  let dex ← loadU8 cfg RScr.dex
  let d := AccountView.dataPtr pool
  let len ← AccountView.dataLen pool
  storeU64 cfg RScr.takeA 0; storeU64 cfg RScr.takeB 0
  storeU64 cfg RScr.decA 0; storeU64 cfg RScr.decB 0
  storeU64 cfg RScr.outFeeBp 25
  if dex == DEX_RAY_AMM_V4 then
    SolanaM.require (len == 752) POErr.badPool
    let isOff : UInt64 := if (← loadU64 d 0) != 6 then 2 else 0
    storeU64 cfg RScr.metaFlags (1 ||| isOff)
    storeU64 cfg RScr.decA (← loadU64 d 32); storeU64 cfg RScr.decB (← loadU64 d 40)
    storeU64 cfg RScr.takeA (← loadU64 d 192); storeU64 cfg RScr.takeB (← loadU64 d 200)
    storeU64 cfg RScr.vaOff 336; storeU64 cfg RScr.vbOff 368
    storeU64 cfg RScr.mintAOff 400; storeU64 cfg RScr.mintBOff 432
    let fn ← loadU64 d 176; let fd ← loadU64 d 184
    storeU64 cfg RScr.outFeeBp (if fd > 0 then (fn * 10_000) / fd else 0)
  else if dex == DEX_RAY_CPMM then
    SolanaM.require (len == 637 && (← loadU64 d 0) == DISC_STATE) POErr.badPool
    let isOff : UInt64 := if ((← loadU8 d 329) &&& 4) != 0 then 2 else 0
    storeU64 cfg RScr.metaFlags (1 ||| isOff)
    storeU64 cfg RScr.vaOff 72; storeU64 cfg RScr.vbOff 104
    storeU64 cfg RScr.mintAOff 168; storeU64 cfg RScr.mintBOff 200
    storeU64 cfg RScr.decA (← loadU8 d 331).toUInt64; storeU64 cfg RScr.decB (← loadU8 d 332).toUInt64
    storeU64 cfg RScr.takeA ((← loadU64 d 341) + (← loadU64 d 357) + (← loadU64 d 397))
    storeU64 cfg RScr.takeB ((← loadU64 d 349) + (← loadU64 d 365) + (← loadU64 d 405))
    if (← pubkeyEq (AccountView.keyPtr aux) (d + 8)) then
      if (← isDexProgram (AccountView.ownerPtr aux) DEX_RAY_CPMM) then
        if (← AccountView.dataLen aux) >= 20 then
          storeU64 cfg RScr.outFeeBp ((← loadU64 (AccountView.dataPtr aux) 12) / 100)
  else if dex == DEX_RAY_CLMM then
    SolanaM.require (len == 1544 && (← loadU64 d 0) == DISC_STATE) POErr.badPool
    let isOff : UInt64 := if ((← loadU8 d 389) &&& 16) != 0 then 2 else 0
    storeU64 cfg RScr.metaFlags (5 ||| isOff) -- hasDec(1) | isCurve(4) | isOff
    storeU64 cfg RScr.mintAOff 73; storeU64 cfg RScr.mintBOff 105
    storeU64 cfg RScr.vaOff 137; storeU64 cfg RScr.vbOff 169
    storeU64 cfg RScr.decA (← loadU8 d 233).toUInt64; storeU64 cfg RScr.decB (← loadU8 d 234).toUInt64
    if (← pubkeyEq (AccountView.keyPtr aux) (d + 9)) then
      if (← isDexProgram (AccountView.ownerPtr aux) DEX_RAY_CLMM) then
        if (← AccountView.dataLen aux) >= 51 then
          storeU64 cfg RScr.outFeeBp ((← loadU32 (AccountView.dataPtr aux) 47).toUInt64 / 100)
  else if dex == DEX_ORCA_WHIRL then
    SolanaM.require (len == 653 && (← loadU64 d 0) == DISC_WHIRL) POErr.badPool
    storeU64 cfg RScr.metaFlags 4 -- isCurve
    storeU64 cfg RScr.mintAOff 101; storeU64 cfg RScr.vaOff 133
    storeU64 cfg RScr.mintBOff 181; storeU64 cfg RScr.vbOff 213
    storeU64 cfg RScr.outFeeBp ((← loadU16 d 45).toUInt64 / 100)
  else if dex == DEX_PUMPSWAP then
    SolanaM.require ((len == 211 || len == 243 || len == 300 || len == 301) && (← loadU64 d 0) == DISC_POOL) POErr.badPool
    SolanaM.require (← isPumpGlobal (AccountView.keyPtr aux)) POErr.badGlobal
    SolanaM.require (← isDexProgram (AccountView.ownerPtr aux) DEX_PUMPSWAP) POErr.badGlobal
    SolanaM.require ((← AccountView.dataLen aux) >= 57) POErr.badGlobal
    let gd := AccountView.dataPtr aux
    SolanaM.require ((← loadU64 gd 0) == DISC_GLOBAL) POErr.badGlobal
    let isOff : UInt64 := if ((← loadU8 gd 56) &&& 0x18) != 0 then 2 else 0
    storeU64 cfg RScr.metaFlags isOff
    storeU64 cfg RScr.mintAOff 43; storeU64 cfg RScr.mintBOff 75
    storeU64 cfg RScr.vaOff 139; storeU64 cfg RScr.vbOff 171
    storeU64 cfg RScr.outFeeBp 25
  else if dex == DEX_METEORA_V2 then
    SolanaM.require (len == 1112 && (← loadU64 d 0) == DISC_POOL) POErr.badPool
    SolanaM.require ((← loadU8 d 484) <= 1) POErr.badPool
    let isOff : UInt64 := if (← loadU8 d 481) != 0 then 2 else 0
    storeU64 cfg RScr.metaFlags (4 ||| isOff)
    storeU64 cfg RScr.mintAOff 168; storeU64 cfg RScr.mintBOff 200
    storeU64 cfg RScr.vaOff 232; storeU64 cfg RScr.vbOff 264
    let z0 ← loadU64 d 16; let z1 ← loadU64 d 24; let z2 ← loadU64 d 32
    let rawFee ← loadU64 d 8
    storeU64 cfg RScr.outFeeBp (if (z0 ||| z1 ||| z2) == 0 then rawFee / 100_000 else 0)
  else
    SolanaM.fail POErr.badPool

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
  storeU64 cfg RScr.outDead Dead.alive
  let dex ← loadU8 cfg RScr.dex
  SolanaM.require (← pubkeyEq (AccountView.keyPtr pool) (cfg + RScr.poolKey)) POErr.badPool
  SolanaM.require (← isDexProgram (AccountView.ownerPtr pool) dex) POErr.badPool
  decodeDexLayout pool aux cfg
  let d := AccountView.dataPtr pool
  let len ← AccountView.dataLen pool
  let mAOff ← loadU64 cfg RScr.mintAOff
  let mBOff ← loadU64 cfg RScr.mintBOff
  let vaOff ← loadU64 cfg RScr.vaOff
  let vbOff ← loadU64 cfg RScr.vbOff
  let mf ← loadU64 cfg RScr.metaFlags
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
  SolanaM.require ((eqABu ||| eqBAu) != 0) POErr.badMint
  let first := eqABu != 0
  let baseDec := (← loadU8 cfg RScr.baseDec).toUInt64
  let quoteDec := (← loadU8 cfg RScr.quoteDec).toUInt64
  let expDecA := if first then baseDec else quoteDec
  let expDecB := if first then quoteDec else baseDec
  if (mf &&& 1) != 0 then
    SolanaM.require ((← loadU64 cfg RScr.decA) == expDecA) POErr.badMint
    SolanaM.require ((← loadU64 cfg RScr.decB) == expDecB) POErr.badMint
  if (mf &&& 2) != 0 then
    storeU64 cfg RScr.outDead Dead.closed
    return ()
  let (rawA, frzA) ← readVault va (d + vaOff) (d + mAOff)
  let (rawB, frzB) ← readVault vb (d + vbOff) (d + mBOff)
  if frzA then
    storeU64 cfg RScr.outDead Dead.frozen
    return ()
  if frzB then
    storeU64 cfg RScr.outDead Dead.frozen
    return ()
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
    SolanaM.require (sLo != 0 || sHi != 0) POErr.priceOverflow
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
    let px ← finishPrice num den decNum decDen cfg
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
    SolanaM.require (rawA >= takeA && rawB >= takeB) POErr.badPool
    let netA := rawA - takeA
    let netB := rawB - takeB
    let bPos ← pumpVirtQuote d len netB dex lPtr
    let bLo ← loadU64 lPtr 0; let bHi ← loadU64 lPtr 8
    if netA == 0 then
      storeU64 cfg RScr.outDead Dead.empty
      return ()
    if !bPos then
      storeU64 cfg RScr.outDead Dead.empty
      return ()
    if first then
      u384SetU128 num bLo bHi; u384SetU64 den netA
    else
      u384SetU64 num netA; u384SetU128 den bLo bHi
    let decNum := if first then expDecA else expDecB
    let decDen := if first then expDecB else expDecA
    let px ← finishPrice num den decNum decDen cfg
    let depth ← computeDepthUsd (if first then netA else netB) (if first then netB else netA) px cfg
    storeU64 cfg RScr.outPrice px
    storeU64 cfg RScr.outDepth depth

@[noinline] def readSolUsdE12 (solPool solVa solVb : AccountView) (fd : Ptr) : SolanaM UInt64 := do
  let dex ← loadU8 fd FeedOff.solDex
  SolanaM.require (← pubkeyEq (AccountView.keyPtr solPool) (fd + FeedOff.solPool)) POErr.badSolPool
  SolanaM.require (← isDexProgram (AccountView.ownerPtr solPool) dex) POErr.badSolPool
  let d := AccountView.dataPtr solPool
  let len ← AccountView.dataLen solPool
  SolanaM.require (dex == DEX_ORCA_WHIRL && len == 653 && (← loadU64 d 0) == DISC_WHIRL) POErr.badSolPool
  let (_, frzA) ← readVault solVa (d + 133) (d + 101)
  let (_, frzB) ← readVault solVb (d + 213) (d + 181)
  SolanaM.require (!frzA) POErr.badSolPool
  SolanaM.require (!frzB) POErr.badSolPool
  let lLo ← loadU64 d 49; let lHi ← loadU64 d 57
  SolanaM.require (lLo != 0 || lHi != 0) POErr.badSolPool
  let sLo ← loadU64 d 65; let sHi ← loadU64 d 73
  SolanaM.require (sLo != 0 || sHi != 0) POErr.badSolPool
  let first := (← loadU8 fd FeedOff.solFirst) != 0
  let num ← stackAlloc 48; let den ← stackAlloc 48
  if first then
    u384SquareU128 num sLo sHi; u384SetPow128 den; u384MulPow10 num 15
  else
    u384SetPow128 num; u384SquareU128 den sLo sHi; u384MulPow10 num 15
  let solPx ← u384DivRoundToU64 num den
  SolanaM.require (solPx > 0) POErr.badSolPool
  return solPx

/-! ### Ring Buffer Median & Depth Bucket Helpers -/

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
      let mnP ← loadU64 buf 152; if px < mnP then storeU64 buf 152 px
      let mxP ← loadU64 buf 160; if px > mxP then storeU64 buf 160 px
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
  let newMin : UInt64 := if low1h <= prevMin then low1h
    else
      let dt := if nowTs > rampTs then nowTs - rampTs else 0
      let dtCap := if dt > 3_600 then 3_600 else dt
      let step := (low1h * dtCap) / 36_000
      let cand := prevMin + step
      if cand <= low1h then cand else low1h
  storeU64 fd FeedOff.minHourDepthUsd newMin
  storeU64 fd FeedOff.depthRampTs nowTs
  let capWhole := capOfUsdU newMin minFeeBp
  storeU64 fd FeedOff.capUsd (capWhole * 1_000_000)

/-! ### Instruction Handlers -/

@[noinline] def checkFeed (feed : AccountView) (progId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) progId) POErr.badFeed
  SolanaM.require ((← AccountView.dataLen feed) == FeedOff.size) POErr.badFeed
  let fd := AccountView.dataPtr feed
  SolanaM.require ((← loadU32 fd FeedOff.magic) == MAGIC_PLOR) POErr.badFeed
  SolanaM.require ((← loadU32 fd FeedOff.magic2) == MAGIC_PLDA) POErr.badFeed
  return fd

def initPoolsLoop (fd ixPtr : Ptr) (numPools p : UInt64) : SolanaM Unit := do
  if h : p >= numPools then return ()
  else
    let src := ixPtr + 120 + (p &&& 3) * PoolOff.size
    let dst := poolEnt fd p
    let dex ← loadU8 src PoolOff.dex
    SolanaM.require (dex <= DEX_METEORA_V2) POErr.badParams
    copyWordsLoop dst src 14 0
    storeU64 dst PoolOff.deadSinceSlot 0
    initPoolsLoop fd ixPtr numPools (p + 1)
termination_by (numPools - p).toNat
decreasing_by exact loop_dec p numPools h

@[noinline] def handleInitFeed (input : Ptr) : SolanaM Unit := do
  let (n, feed, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 1) Err.invalidInstructionData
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
  initPoolsLoop fd ix.ptr numPools 0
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

@[noinline] def updatePoolLife (fd : Ptr) (idx deadCode nowSlot numPools : UInt64) : SolanaM Bool := do
  let pe := poolEnt fd idx
  let st ← loadU64 pe PoolOff.deadSinceSlot
  if deadCode != Dead.alive then
    if st == 0 || (st >>> 63) == 1 then
      storeU64 pe PoolOff.deadSinceSlot nowSlot
    return false
  else
    if st == 0 then return true
    if numPools < 3 then
      storeU64 pe PoolOff.deadSinceSlot 0
      return true
    if (st >>> 63) == 0 then
      storeU64 pe PoolOff.deadSinceSlot (nowSlot ||| 0x8000000000000000)
      return false
    else
      let revStart := st &&& 0x7FFFFFFFFFFFFFFF
      if nowSlot >= revStart && nowSlot - revStart >= REVIVE_SLOTS then
        storeU64 pe PoolOff.deadSinceSlot 0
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

@[noinline] def recordPoolResult (fd cfg cscr : Ptr) (idx : UInt64) : SolanaM Unit := do
  let px ← loadU64 cfg RScr.outPrice
  let dep ← loadU64 cfg RScr.outDepth
  let fee ← loadU64 cfg RScr.outFeeBp
  let dead ← loadU64 cfg RScr.outDead
  let off := (idx &&& 3) * 8
  storeU64 fd (FeedOff.lastPoolPx + off) px
  storeU64 fd (FeedOff.lastPoolDepth + off) dep
  storeU64 fd (FeedOff.poolFeeBp + off) fee
  let mf ← loadU64 cscr CScr.minFee
  if fee < mf then storeU64 cscr CScr.minFee fee
  let nowSlot ← loadU64 cscr CScr.nowSlot
  let numPools ← loadU64 cscr CScr.numPools
  let alive ← updatePoolLife fd idx dead nowSlot numPools
  if alive then
    let nl ← loadU64 cscr CScr.numLive
    storeU64 cscr (CScr.livePxs + (nl &&& 3) * 8) px
    storeU64 cscr CScr.numLive (nl + 1)
    let lm ← loadU64 cscr CScr.liveMask
    storeU64 cscr CScr.liveMask (lm ||| ((1 : UInt64) <<< idx))
    storeU64 cscr (CScr.d0 + off) dep

@[noinline] def handleCrank (input scratch : Ptr) : SolanaM Unit := do
  let (n, feed, ix, progId) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  let fd ← checkFeed feed progId
  let numPools := (← loadU8 fd FeedOff.numPools).toUInt64
  SolanaM.require (n >= 6 + numPools * 3) Err.invalidInstructionData
  let ixs     ← AccountView.nextCursor feed
  let auxAcc  ← AccountView.nextCursor ixs
  let solPool ← AccountView.nextCursor auxAcc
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
  let p0 ← AccountView.nextCursor solVb; let va0 ← AccountView.nextCursor p0; let vb0 ← AccountView.nextCursor va0
  loadPoolCfg fd cfg 0 solPxE12
  readPoolCore p0 va0 vb0 auxAcc cfg
  recordPoolResult fd cfg cscr 0
  -- Pool 1 & 2
  if numPools >= 2 then
    let p1 ← AccountView.nextCursor vb0; let va1 ← AccountView.nextCursor p1; let vb1 ← AccountView.nextCursor va1
    loadPoolCfg fd cfg 1 solPxE12
    readPoolCore p1 va1 vb1 auxAcc cfg
    recordPoolResult fd cfg cscr 1
    if numPools == 3 then
      let p2 ← AccountView.nextCursor vb1; let va2 ← AccountView.nextCursor p2; let vb2 ← AccountView.nextCursor va2
      loadPoolCfg fd cfg 2 solPxE12
      readPoolCore p2 va2 vb2 auxAcc cfg
      recordPoolResult fd cfg cscr 2
  let liveMask ← loadU64 cscr CScr.liveMask
  let numLive ← loadU64 cscr CScr.numLive
  storeU8 fd FeedOff.liveMask liveMask.toUInt8
  let cDepth := countedDepthU numPools (← loadU64 cscr CScr.d0) (← loadU64 cscr CScr.d1) (← loadU64 cscr CScr.d2)
  updateDepthAndCap fd cDepth (← loadU64 cscr CScr.minFee) nowTs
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
    storeU64 rbuf 152 0xFFFFFFFFFFFFFFFF
    storeU64 rbuf 160 0
    let maxWin := (← loadU16 fd FeedOff.maxWindowSlots).toUInt64
    collectRingLoop fd rbuf nowSlot maxWin 0
    let freshCnt ← loadU64 rbuf 128
    let minS ← loadU64 rbuf 136; let maxS ← loadU64 rbuf 144
    let minP ← loadU64 rbuf 152; let maxP ← loadU64 rbuf 160
    let minSamp := (← loadU8 fd FeedOff.minSamples).toUInt64
    let minSpan := (← loadU16 fd FeedOff.minSpanSlots).toUInt64
    let ready := freshCnt >= minSamp && maxS >= minS && (maxS - minS) >= minSpan
    if ready then
      let med ← lowerMedianU rbuf freshCnt
      let conf := (maxP - minP) / 2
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
        u384SquareU128 num sLo sHi; u384SetPow128 den; u384MulPow10 num 15
      else
        u384SetPow128 num; u384SquareU128 den sLo sHi; u384MulPow10 num 15
      u384DivRoundToU64 num den
    else pure (0 : UInt64)
  storeU64 cfg RScr.solPxE12 solPxE12
  readPoolCore pool va vb aux cfg
  log64 EVT_READ_ONE (← loadU64 cfg RScr.outPrice) (← loadU64 cfg RScr.outDepth) (← loadU64 cfg RScr.outFeeBp) (← loadU64 cfg RScr.outDead)

/-! ### Op 3 `UpdateDepth`: Verified CLMM / Whirlpool Tick-Array Walk (±25% Band) -/

/-- `st` (80 B):
    0: curBiased, 8: minLiqLo, 16: minLiqHi, 24: dnLo, 32: dnHi,
    40: upLo, 48: upHi, 56: loTick, 64: hiTick, 72: every (and startBiased@80) -/
@[noinline] def applyTickNet (st : Ptr) (tBiased netLo netHi : UInt64) : SolanaM Unit := do
  let loT ← loadU64 st 56; let hiT ← loadU64 st 64
  if tBiased < loT then return ()
  if tBiased > hiT then return ()
  let curT ← loadU64 st 0
  if tBiased > curT then
    let lLo ← loadU64 st 40; let lHi ← loadU64 st 48
    let nLo := lLo + netLo; let c : UInt64 := if nLo < lLo then 1 else 0
    let nHi := lHi + netHi + c
    let (cLo, cHi) := if (nHi >>> 63) != 0 then (0, 0) else (nLo, nHi)
    storeU64 st 40 cLo; storeU64 st 48 cHi
    let mlLo ← loadU64 st 8; let mlHi ← loadU64 st 16
    if cHi < mlHi then
      storeU64 st 8 cLo; storeU64 st 16 cHi
    else if cHi == mlHi then
      if cLo < mlLo then do storeU64 st 8 cLo; storeU64 st 16 cHi
  else
    let lLo ← loadU64 st 24; let lHi ← loadU64 st 32
    let b : UInt64 := if lLo < netLo then 1 else 0
    let nLo := lLo - netLo; let nHi := lHi - netHi - b
    let (cLo, cHi) := if (nHi >>> 63) != 0 then (0, 0) else (nLo, nHi)
    storeU64 st 24 cLo; storeU64 st 32 cHi
    let mlLo ← loadU64 st 8; let mlHi ← loadU64 st 16
    if cHi < mlHi then
      storeU64 st 8 cLo; storeU64 st 16 cHi
    else if cHi == mlHi then
      if cLo < mlLo then do storeU64 st 8 cLo; storeU64 st 16 cHi

def scanRayTicksLoop (ta st : Ptr) (i : UInt64) : SolanaM Unit := do
  if h : i >= 60 then return ()
  else
    let o := 44 + i * 168
    let grossLo ← loadU64 ta (o + 20); let grossHi ← loadU64 ta (o + 28)
    if grossLo != 0 || grossHi != 0 then
      let tB : UInt64 := (← loadU32 ta o).toUInt64 ^^^ 0x80000000
      applyTickNet st tB (← loadU64 ta (o + 4)) (← loadU64 ta (o + 12))
    scanRayTicksLoop ta st (i + 1)
termination_by (60 - i).toNat
decreasing_by exact loop_dec i 60 h

def scanWhirlFixedLoop (ta st : Ptr) (i : UInt64) : SolanaM Unit := do
  if h : i >= 88 then return ()
  else
    let o := 12 + i * 113
    if (← loadU8 ta o) != 0 then
      let startB ← loadU64 st 80
      let every ← loadU64 st 72
      applyTickNet st (startB + i * every) (← loadU64 ta (o + 1)) (← loadU64 ta (o + 9))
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
      let startB ← loadU64 st 80
      let every ← loadU64 st 72
      applyTickNet st (startB + idx * every) (← loadU64 ta (o + 1)) (← loadU64 ta (o + 9))
      scanWhirlDynLoop ta st talen (o + 113) (idx + 1)
termination_by (88 - idx).toNat
decreasing_by
  all_goals exact loop_dec idx 88 h

def scanTickArraysLoop (curAcc pool : AccountView) (st : Ptr) (dex : UInt8) (left : UInt64) : SolanaM Unit := do
  if h : left == 0 then return ()
  else
    let ta ← AccountView.nextCursor curAcc
    SolanaM.require (← isDexProgram (AccountView.ownerPtr ta) dex) POErr.badTickArray
    let tad := AccountView.dataPtr ta
    let talen ← AccountView.dataLen ta
    if dex == DEX_RAY_CLMM then
      SolanaM.require (talen == 10_240 && (← loadU64 tad 0) == DISC_RAY_STEPS) POErr.badTickArray
      SolanaM.require (← pubkeyEq (tad + 8) (AccountView.keyPtr pool)) POErr.badTickArray
      scanRayTicksLoop tad st 0
    else
      let disc ← loadU64 tad 0
      if disc == DISC_WHIRL_FIXED then
        SolanaM.require (talen == 9_988) POErr.badTickArray
        SolanaM.require (← pubkeyEq (tad + 9956) (AccountView.keyPtr pool)) POErr.badTickArray
        storeU64 st 80 ((← loadU32 tad 8).toUInt64 ^^^ 0x80000000)
        scanWhirlFixedLoop tad st 0
      else if disc == DISC_WHIRL_DYNAMIC then
        SolanaM.require (talen >= 148) POErr.badTickArray
        SolanaM.require (← pubkeyEq (tad + 12) (AccountView.keyPtr pool)) POErr.badTickArray
        storeU64 st 80 ((← loadU32 tad 8).toUInt64 ^^^ 0x80000000)
        scanWhirlDynLoop tad st talen 60 0
      else
        SolanaM.fail POErr.badTickArray
    scanTickArraysLoop ta pool st dex (left - 1)
termination_by left.toNat
decreasing_by exact dec_step left h

@[noinline] def handleUpdateDepth (input scratch : Ptr) : SolanaM Unit := do
  let (n, feed, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 9 && ix.len >= 3) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  let fd ← checkFeed feed progId
  let numPools := (← loadU8 fd FeedOff.numPools).toUInt64
  let poolIdx := (← loadU8 ix.ptr 1).toUInt64
  let numTa := (← loadU8 ix.ptr 2).toUInt64
  SolanaM.require (poolIdx < numPools && numTa >= 1 && numTa <= 16) POErr.badParams
  SolanaM.require (n >= 8 + numTa) Err.invalidInstructionData
  let pool    ← AccountView.nextCursor feed
  let va      ← AccountView.nextCursor pool
  let vb      ← AccountView.nextCursor va
  let aux     ← AccountView.nextCursor vb
  let solPool ← AccountView.nextCursor aux
  let solVa   ← AccountView.nextCursor solPool
  let solVb   ← AccountView.nextCursor solVa
  let (_, nowTs) ← OldOracle.getClockSlotAndTs
  let usesSol := ((← loadU8 fd FeedOff.flags) &&& 1) != 0
  let solPxE12 ← if usesSol then readSolUsdE12 solPool solVa solVb fd else pure (0 : UInt64)
  let cfg := scratch
  loadPoolCfg fd cfg poolIdx solPxE12
  let dex ← loadU8 cfg RScr.dex
  SolanaM.require (dex == DEX_RAY_CLMM || dex == DEX_ORCA_WHIRL) POErr.badParams
  readPoolCore pool va vb aux cfg
  let px ← loadU64 cfg RScr.outPrice
  let dead ← loadU64 cfg RScr.outDead
  SolanaM.require (dead == Dead.alive && px > 0) POErr.badPool
  let pd := AccountView.dataPtr pool
  let st := scratch + RScr.size
  let sPtr := scratch + RScr.size + 112
  if dex == DEX_RAY_CLMM then
    let (a, _) ← readVault va (pd + 137) (pd + 73)
    let (b, _) ← readVault vb (pd + 169) (pd + 105)
    storeU64 st 88 a; storeU64 st 96 b
    let curB : UInt64 := (← loadU32 pd 269).toUInt64 ^^^ 0x80000000
    storeU64 st 0 curB; storeU64 st 56 (curB - BAND_STEPS); storeU64 st 64 (curB + BAND_STEPS)
    storeU64 st 72 (← loadU16 pd 235).toUInt64
    let lLo ← loadU64 pd 237; let lHi ← loadU64 pd 245
    storeU64 st 8 lLo; storeU64 st 16 lHi; storeU64 st 24 lLo; storeU64 st 32 lHi; storeU64 st 40 lLo; storeU64 st 48 lHi
    storeU64 sPtr 0 (← loadU64 pd 253); storeU64 sPtr 8 (← loadU64 pd 261)
  else
    let (a, _) ← readVault va (pd + 133) (pd + 101)
    let (b, _) ← readVault vb (pd + 213) (pd + 181)
    storeU64 st 88 a; storeU64 st 96 b
    let curB : UInt64 := (← loadU32 pd 81).toUInt64 ^^^ 0x80000000
    storeU64 st 0 curB; storeU64 st 56 (curB - BAND_STEPS); storeU64 st 64 (curB + BAND_STEPS)
    storeU64 st 72 (← loadU16 pd 41).toUInt64
    let lLo ← loadU64 pd 49; let lHi ← loadU64 pd 57
    storeU64 st 8 lLo; storeU64 st 16 lHi; storeU64 st 24 lLo; storeU64 st 32 lHi; storeU64 st 40 lLo; storeU64 st 48 lHi
    storeU64 sPtr 0 (← loadU64 pd 65); storeU64 sPtr 8 (← loadU64 pd 73)
  scanTickArraysLoop solVb pool st dex numTa
  let vaAmt ← loadU64 st 88
  let vbAmt ← loadU64 st 96
  let (aEff, bEff) ← clEffectiveAmounts vaAmt vbAmt (st + 8) sPtr
  let mintAOff : UInt64 := if dex == DEX_RAY_CLMM then 73 else 101
  let first ← pubkeyEq (pd + mintAOff) (cfg + RScr.baseMint)
  let evenDepth ← computeDepthUsd (if first then aEff else bEff) (if first then bEff else aEff) px cfg
  storeU64 fd (FeedOff.lastPoolDepth + (poolIdx &&& 3) * 8) evenDepth
  storeU64 fd (FeedOff.poolFeeBp + (poolIdx &&& 3) * 8) (← loadU64 cfg RScr.outFeeBp)
  let d0 ← loadU64 fd (FeedOff.lastPoolDepth + 0)
  let d1 ← loadU64 fd (FeedOff.lastPoolDepth + 8)
  let d2 ← loadU64 fd (FeedOff.lastPoolDepth + 16)
  let f0 ← loadU64 fd (FeedOff.poolFeeBp + 0)
  let f1 ← loadU64 fd (FeedOff.poolFeeBp + 8)
  let f2 ← loadU64 fd (FeedOff.poolFeeBp + 16)
  let mf1 := if numPools >= 2 && f1 < f0 then f1 else f0
  let minFee := if numPools == 3 && f2 < mf1 then f2 else mf1
  let cDepth := countedDepthU numPools d0 d1 d2
  updateDepthAndCap fd cDepth minFee nowTs
  log64 EVT_DEPTH poolIdx evenDepth cDepth (← loadU64 fd FeedOff.capUsd)

/-! ### Entrypoint -/

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  let scratch ← stackAlloc 352
  if op == 0 then handleInitFeed input
  else if op == 1 then handleCrank input scratch
  else if op == 2 then handleReadOne input scratch
  else if op == 3 then handleUpdateDepth input scratch
  else SolanaM.fail Err.invalidInstructionData

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.PoolOracle
