import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TransactionHandler
import Percolator.Matchers.Impl.OracleAmmStored

/-!
# Percolator.Matchers.Impl.OracleAmmCreate

`CreateOracleAmm`: the parameters of a context, without its markets. Accounts: `0: ctx (W, S)`,
`1: lpPfl`, `2: percProg`. Instruction, 72 bytes: `[0, paused, n, pad, base@4, reduce@12, skew@20,
impact@28, confMult@36, maxUtil@44, cross, toxic, basis, quad, vol, decay (u16 each, from 52),
cooldown@64]`.

The context carries `MAGIC_AMM_BUILDING`, so quote, exit and vault checks refuse it until its `n`
markets are added.
-/

set_option autoImplicit false

namespace Percolator.OracleAmmMatcher.Dsl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent

/-- "BLDG": a context that does not yet have all its markets. -/
def MAGIC_AMM_BUILDING : UInt32 := 0x47444C42

/-- One byte each: the declared number of markets and the number added so far. -/
def AmmOff.declaredCount : UInt64 := 270
def AmmOff.filledCount : UInt64 := 271

structure AmmParams where
  paused   : UInt8
  count    : UInt8
  base     : UInt64
  reduce   : UInt64
  skew     : UInt64
  impact   : UInt64
  confMult : UInt64
  maxUtil  : UInt64
  /-- cross, toxic, basis and quad, 16 bits each from the low end -/
  packed   : UInt64
  /-- vol and decay, 16 bits each -/
  volDecay : UInt64
  cooldown : UInt64

structure CreateView where
  params   : AmmParams
  lpPfl    : Pubkey
  percProg : Pubkey
  dex      : Pubkey
  equity   : UInt64

/-- The limits on the quoting parameters. -/
@[inline] def paramsOk (p : AmmParams) : Bool :=
  let cross := p.packed &&& 0xFFFF
  let toxic := (p.packed >>> 16) &&& 0xFFFF
  let basis := (p.packed >>> 32) &&& 0xFFFF
  let quad := p.packed >>> 48
  let vol := p.volDecay &&& 0xFFFF
  p.base >= 1 && p.reduce <= p.base && p.base <= BPS_DEN && cross <= p.base &&
    p.skew <= BPS_DEN && p.skew + cross <= p.base + p.reduce &&
    p.impact <= BPS_DEN && quad <= BPS_DEN && toxic <= BPS_DEN && basis <= 50_000 && vol <= 50_000 &&
    p.confMult >= 10_000 && p.confMult <= 50_000 && p.maxUtil >= 1 && p.maxUtil <= 20_000 &&
    p.cooldown <= MAX_AMM_COOLDOWN

@[inline] def createRead : Query (Fin 3) 72 CreateView := do
  Query.check ((← Query.tag 0 AmmOff.magic) == 0) Err.accountAlreadyInitialized
  Query.check (!(← Query.same (.account 2) .program)) PErr.invalidParams
  Query.check ((← Query.ixLen) >= 72) Err.invalidInstructionData
  let paused ← Query.argByteAt 1
  let count ← Query.argByteAt 2
  Query.check (paused <= 1 && count.toUInt64 >= 1 && count.toUInt64 <= MAX_LEGS) PErr.invalidParams
  let base ← Query.arg 4
  let reduce ← Query.arg 12
  let skew ← Query.arg 20
  let impact ← Query.arg 28
  let confMult ← Query.arg 36
  let maxUtil ← Query.arg 44
  let packed ← Query.arg 52
  let tail ← Query.arg 56
  let cooldown ← Query.arg 64
  let params : AmmParams :=
    ⟨paused, count, base, reduce, skew, impact, confMult, maxUtil, packed, tail >>> 32, cooldown⟩
  Query.check (paramsOk params) PErr.invalidParams
  let lpPfl ← DslPubkeyQuery.readKey 1
  let percProg ← DslPubkeyQuery.readKey 2
  let dex ← DslPubkeyQuery.pubkeyField 1 PflOff.dex
  let capital ← Query.word 1 PflOff.capital
  let locked ← Query.word 1 PflOff.totalLockedMm
  return ⟨params, lpPfl, percProg, dex, ammSatAdd64 capital locked⟩

/-- Every word of the header. The market slots are written by the instructions that add them. -/
@[inline] def createFields (v : CreateView) : LeanSVM.Writes :=
  let p := v.params
  Writes.nil
    |>.put 0 MAGIC_AMM_BUILDING.toUInt64
    |>.put 8 0 |>.put 16 0 |>.put 24 0 |>.put 32 0 |>.put 40 0 |>.put 48 0 |>.put 56 0 |>.put 64 0
    |>.put 72 0
    |>.put 80 v.lpPfl.w0 |>.put 88 v.lpPfl.w1 |>.put 96 v.lpPfl.w2 |>.put 104 v.lpPfl.w3
    |>.put 112 v.dex.w0 |>.put 120 v.dex.w1 |>.put 128 v.dex.w2 |>.put 136 v.dex.w3
    |>.put AmmOff.baseSpreadBps p.base
    |>.put AmmOff.reduceSpreadBps p.reduce
    |>.put AmmOff.maxSkewBps p.skew
    -- paused, allowedCount = 0, then cross, toxic and basis
    |>.put AmmOff.paused (p.paused.toUInt64 ||| (p.packed <<< 16))
    |>.put 176 0 |>.put 184 0 |>.put 192 0 |>.put 200 0 |>.put 208 0 |>.put 216 0 |>.put 224 0
    |>.put 232 0
    |>.put AmmOff.impactBps p.impact
    |>.put AmmOff.confMultBps p.confMult
    |>.put AmmOff.maxUtilBps p.maxUtil
    -- quad, vol, decay, then the declared and the filled count
    |>.put AmmOff.quadImpactBps
      ((p.packed >>> 48) ||| (p.volDecay <<< 16) ||| (p.count.toUInt64 <<< 48))
    |>.put 272 v.percProg.w0 |>.put 280 v.percProg.w1 |>.put 288 v.percProg.w2 |>.put 296 v.percProg.w3
    |>.put AmmOff.cooldownSlots p.cooldown
    |>.put AmmOff.startSlot 0
    |>.put AmmOff.exitRequestSlot 0 |>.put AmmOff.exitUnlockSlot 0
    |>.put AmmOff.totalFillCount 0 |>.put AmmOff.totalVolumeQty 0
    |>.put AmmOff.totalVolumeNotional 0 |>.put AmmOff.cumActiveSlots 0
    |>.put AmmOff.lastRewardSlot 0
    |>.put AmmOff.minEquity v.equity

@[inline] def createHandler (_now : UInt64) : Handler 1 (Fin 3) 72 CreateView Unit where
  targets := fun _ => 0
  specs :=
    [(0, { writable := true, signer := true, owner := .program, minSize := Stored.size,
           exactSize := some Stored.size }),
     (1, { owner := .account 2, minSize := PflOff.size, exactSize := some PflOff.size,
           tag := some (PflOff.magic, MAGIC_PORTFOLIO) }),
     (2, {})]
  errAlias := PErr.aliasedAccounts
  read := createRead
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun _ v _ _ => createFields v
  event := fun v _ _ => ⟨11, v.params.count.toUInt64, v.params.base, v.params.confMult, v.equity⟩

def createAmm (input : Ptr) : SolanaM Unit := do
  dsl_entry createHandler getClockSlot PErr.aliasedAccounts input

end Percolator.OracleAmmMatcher.Dsl
