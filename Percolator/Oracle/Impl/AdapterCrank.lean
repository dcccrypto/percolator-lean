import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.TransactionHandler
import Percolator.Records
import Percolator.Oracle.Impl.AdapterCrankPlan
import Percolator.Oracle.Records

/-!
# Percolator.Oracle.Impl.AdapterCrank

The adapter account with its two recorded sides, and the crank as one declared handler for every
feed format. Accounts: `0: adapter`, `1: mkt (W)`, `2: oracAuth`, `3: percProg`. Instruction:
`[1]`.
-/

set_option autoImplicit false

namespace Percolator.Oracle

open LeanSVM
open LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.OracleAdapter

/- The words of one side of the adapter's record, from the side's start. -/
namespace SideOff
  def seen     : UInt64 := 0
  def live     : UInt64 := 8
  def id       : UInt64 := 16
  def price    : UInt64 := 24
  def conf     : UInt64 := 32
  def time     : UInt64 := 40
  def lookedAt : UInt64 := 48
end SideOff

variable {ι : Type} {l : Nat}

@[inline] def sideQ (i : ι) (at_ : UInt64) : Query ι l Side := do
  let seen ← Query.word i (at_ + SideOff.seen)
  let live ← Query.word i (at_ + SideOff.live)
  let id ← Query.word i (at_ + SideOff.id)
  let price ← Query.word i (at_ + SideOff.price)
  let conf ← Query.word i (at_ + SideOff.conf)
  let time ← Query.word i (at_ + SideOff.time)
  let lookedAt ← Query.word i (at_ + SideOff.lookedAt)
  return ⟨seen, live != 0, id, price, conf, time, lookedAt⟩

/-- What a crank reads: the setup, both sides, the average and the market. -/
structure CrankState where
  flags     : UInt8
  basePyth  : Bool
  quotePyth : Bool
  base      : Side
  quote     : Side
  average   : Average
  maxAge    : UInt64
  maxConf   : UInt64
  alpha     : UInt64
  fundBps   : UInt64
  horizon   : UInt64
  market    : CrankMarket
  bump      : UInt8

@[inline] def crankStateRead : Query (Fin 4) l CrankState := do
  Query.check (← Query.same (.account 3) (.field 0 Rec.Adapter.percProgOff)) OErr.progMismatch
  Query.check (← Query.same (.account 1) (.field 0 Rec.Adapter.marketOff)) PErr.marketMismatch
  -- the same market as at Init: an address can get a new market after the old one is closed, and another
  -- DEX counts its own numbers
  Query.check (← Query.same (.field 1 Percolator.Rec.Market.dexOff) (.field 0 Rec.Adapter.dexOff)) PErr.marketMismatch
  Query.check ((← Query.word 1 Percolator.Rec.Market.marketIdOff) == (← Query.word 0 Rec.Adapter.marketIdOff))
    PErr.marketMismatch
  let bump ← Query.byte 0 Rec.Adapter.pdaBumpOff
  let feedType ← Query.byte 0 Rec.Adapter.feedTypeOff
  let quoteType ← Query.byte 0 Rec.Adapter.quoteFeedTypeOff
  let flags ← Query.byte 0 Rec.Adapter.flagsOff
  let base ← sideQ 0 Rec.Adapter.baseSeenOff
  let quote ← sideQ 0 Rec.Adapter.quoteSeenOff
  let value ← Query.word 0 Rec.Adapter.averageOff
  let movedAt ← Query.word 0 Rec.Adapter.movedAtOff
  let maxAge ← Query.word 0 Rec.Adapter.maxFeedAgeOff
  let maxConf ← Query.word 0 Rec.Adapter.maxConfBpsOff
  let alpha ← Query.word 0 Rec.Adapter.ewmaAlphaBpsOff
  let fundBps ← Query.word 0 Rec.Adapter.fundingBpsOff
  let horizon ← Query.word 1 Percolator.Rec.Market.maxStalenessOff
  let mark ← Query.word 1 Percolator.Rec.Market.markPriceOff
  let lastSlot ← Query.word 1 Percolator.Rec.Market.lastOracleSlotOff
  let maxMove ← Query.word 1 Percolator.Rec.Market.maxMoveBpsOff
  let fundCfg ← Query.word 1 Percolator.Rec.Market.fundingCfgOff
  let oiL ← Query.word 1 Percolator.Rec.Market.oiLongOff
  let oiS ← Query.word 1 Percolator.Rec.Market.oiShortOff
  let rL ← Query.word 1 Percolator.Rec.Market.rawBasisLongOff
  let rS ← Query.word 1 Percolator.Rec.Market.rawBasisShortOff
  return ⟨flags, feedType == FEED_PYTH_V2, quoteType == FEED_PYTH_V2, base, quote,
    ⟨value, movedAt⟩, maxAge, maxConf, alpha, fundBps, horizon,
    ⟨mark, maxMove, fundCfg, lastSlot, oiL == 0 && oiS == 0 && rL == 0 && rS == 0⟩, bump⟩

/-- The price decision on what was read. -/
@[inline] def CrankState.plan (s : CrankState) (now : Now) : Query.Scalar Update :=
  let hybrid := (s.flags &&& FLAG_HYBRID_AH) != 0
  adapterCrank s.base s.basePyth ((s.flags &&& FLAG_HAS_QUOTE) != 0) s.quote s.quotePyth
    s.average ⟨s.maxAge, s.maxConf, s.alpha != 0 || hybrid, hybrid, s.horizon⟩ s.market s.fundBps
    now

@[inline] def callSlots (adp mkt auth percProg : AccountView) (i : Fin 4) : AccountView :=
  match i.val with
  | 0 => adp
  | 1 => mkt
  | 2 => auth
  | _ => percProg

/-- `percolator::UpdateOracle(mkt, oracAuth, mark, sign, fund)`, signed by `["orac", adp, bump]`. -/
@[noinline] def callAdapterUpdate (adp mkt auth percProg : AccountView) (mark : UInt64)
    (sign : UInt8) (fund : UInt64) (bump : UInt8) : SolanaM Unit :=
  let p : Query.Cursor (Fin 4) :=
    LeanSVM.Verify.Query.Cursor.fixed
      (callSlots adp mkt auth percProg)
      ⟨0, 0⟩ 0
  unroll_handler [invokeBoundExt, CallSigner.write, PdaSpecN.write, keyPtrExt, callSlots]
    (invokeBoundExt (.field (0 : Fin 4) Rec.Adapter.percProgOff) 184 24 (p.slot 3)
      (IxBytes.u8 IxOp.updateOracle
        (IxBytes.u64 mark (IxBytes.u8 sign (IxBytes.u64 fund IxBytes.nil))))
      (BoundEntries.cons 1 true false (BoundEntries.cons 2 false true BoundEntries.nil))
      (some (.seeds { tag := TAG_ORAC_AUTH, seed1 := some (.account 0), bump })) p Err.incorrectProgramId)

/-- The crank. It writes nothing of its own. -/
@[inline] def adapterCrankHandler (time : UInt64) :
    LeanSVM.Verify.Handler 0 (Fin 4) 1 CrankState Update where
  targets := fun i => i.elim0
  specs :=
    [(0, { owner := .program, minSize := Rec.Adapter.size, exactSize := some Rec.Adapter.size,
           tag := some (0, MAGIC_ADAPTER) }),
     (1, { writable := true, owner := .account 3, minSize := Percolator.Rec.Market.size,
           exactSize := some Percolator.Rec.Market.size, tag := some ((0 : UInt64), MAGIC_MARKET) })]
  errAlias := PErr.aliasedAccounts
  read := crankStateRead
  compute := fun s slot => s.plan ⟨slot, time⟩
  fields := fun i _ _ _ => i.elim0
  event := fun _ slot u => ⟨1, u.mark, slot, u.fund, 0⟩
  after := fun s _ u p =>
    callAdapterUpdate (p.slot 0) (p.slot 1) (p.slot 2) (p.slot 3) u.mark u.fundSign u.fund s.bump

def crankAdapter (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entryTimed
    (fun now => adapterCrankHandler now.unixTime) Handler.getClockNow PErr.aliasedAccounts input)

end Percolator.Oracle
