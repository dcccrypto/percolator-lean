import Percolator.Matchers.Audit.OracleAmmMatcher
import Percolator.Matchers.Abi.LimitMatcher
import LeanSVM.Sha256

/-!
# Percolator.Matchers.Abi.OracleAmmMatcher

Canonical fixtures and executable `#guard` ABI tests directly exercising REAL compiled
`Percolator.OracleAmmMatcher.entrypoint` on serialized Solana transactions across Ops 0, 2,
3, 4, and retired/unknown opcodes (including retired Op 1).
-/
namespace Percolator.Matchers.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

abbrev aPid      : Pubkey := ⟨220, 0, 0, 0⟩
abbrev aCtxKey   : Pubkey := ⟨221, 0, 0, 0⟩
abbrev aPflKey   : Pubkey := ⟨222, 0, 0, 0⟩
abbrev aPercKey  : Pubkey := ⟨223, 0, 0, 0⟩
abbrev aDexKey   : Pubkey := ⟨224, 0, 0, 0⟩
abbrev aFeedKey  : Pubkey := ⟨225, 0, 0, 0⟩
abbrev aFeedOwn  : Pubkey := ⟨226, 0, 0, 0⟩
abbrev aMktKey   : Pubkey := ⟨227, 0, 0, 0⟩
abbrev aAdpKey   : Pubkey := ⟨228, 0, 0, 0⟩
abbrev aAdpOwn   : Pubkey := ⟨229, 0, 0, 0⟩
abbrev aOwnerKey : Pubkey := ⟨230, 0, 0, 0⟩
abbrev aOtherKey : Pubkey := ⟨231, 0, 0, 0⟩

def u16ToLeBytes (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

def pdaMarkerBytes : List UInt8 :=
  u64ToLeBytes 0x446d6172676f7250 ++ u64ToLeBytes 0x6441646576697265 ++
    u32ToLeBytes 0x73657264 ++ [0x73]

def aOracPdaBytes : List UInt8 :=
  LeanSVM.Sha256.hash
    (u32ToLeBytes TAG_ORAC_AUTH ++ pubkeyToBytes aAdpKey ++ [255] ++
      pubkeyToBytes aAdpOwn ++ pdaMarkerBytes)

def mkFreshAmmCtx : ChainAcct :=
  ⟨aCtxKey, aPid, 1, ⟨⟨List.replicate AmmOff.size.toNat 0⟩⟩, false⟩

def mkInitAmmCtx (paused : UInt8 := 0) (cooldown exitReq exitUnl : UInt64 := 0) : ChainAcct :=
  let b0 := List.replicate AmmOff.size.toNat 0
  let b1 := patchBytes b0 AmmOff.magic.toNat (u32ToLeBytes MAGIC_MRET)
  let b2 := patchBytes b1 AmmOff.lpPfl.toNat (pubkeyToBytes aPflKey)
  let b3 := patchBytes b2 AmmOff.dex.toNat (pubkeyToBytes aDexKey)
  let b4 := patchBytes b3 AmmOff.baseSpreadBps.toNat (u64ToLeBytes 50)
  let b5 := patchBytes b4 AmmOff.reduceSpreadBps.toNat (u64ToLeBytes 20)
  let b6 := patchBytes b5 AmmOff.maxSkewBps.toNat (u64ToLeBytes 30)
  let b7 := patchBytes b6 AmmOff.paused.toNat [paused, 1]
  let b8 := patchBytes b7 AmmOff.allowedMarkets.toNat (u64ToLeBytes 1)
  let b9 := patchBytes b8 AmmOff.impactBps.toNat (u64ToLeBytes 20)
  let b10 := patchBytes b9 AmmOff.confMultBps.toNat (u64ToLeBytes 10_000)
  let b11 := patchBytes b10 AmmOff.maxUtilBps.toNat (u64ToLeBytes 10_000)
  let b12 := patchBytes b11 AmmOff.percolatorProg.toNat (pubkeyToBytes aPercKey)
  let b13 := patchBytes b12 AmmOff.cooldownSlots.toNat (u64ToLeBytes cooldown)
  let b14 := patchBytes b13 AmmOff.startSlot.toNat (u64ToLeBytes 5)
  let b15 := patchBytes b14 AmmOff.exitRequestSlot.toNat (u64ToLeBytes exitReq)
  let b16 := patchBytes b15 AmmOff.exitUnlockSlot.toNat (u64ToLeBytes exitUnl)
  let b17 := patchBytes b16 AmmOff.lastRewardSlot.toNat (u64ToLeBytes 5)
  let sOff := AmmOff.slotsBase.toNat
  let b18 := patchBytes b17 (sOff + AmmSlotOff.feedType.toNat) [FEED_CUSTOM, 0, 0, 0]
  let b19 := patchBytes b18 (sOff + AmmSlotOff.tradeFeeBps.toNat) (u16ToLeBytes 5 ++ u16ToLeBytes 500)
  let b20 := patchBytes b19 (sOff + AmmSlotOff.maxInvQty.toNat) (u64ToLeBytes 1_000_000)
  let b21 := patchBytes b20 (sOff + AmmSlotOff.maxFillQty.toNat) (u64ToLeBytes 500_000)
  let b22 := patchBytes b21 (sOff + AmmSlotOff.maxFeedAge.toNat) (u64ToLeBytes 20)
  let b23 := patchBytes b22 (sOff + AmmSlotOff.maxConfBps.toNat) (u64ToLeBytes 200)
  let b24 := patchBytes b23 (sOff + AmmSlotOff.feedAccount.toNat) (pubkeyToBytes aFeedKey)
  let b25 := patchBytes b24 (sOff + AmmSlotOff.feedOwner.toNat) (pubkeyToBytes aFeedOwn)
  let b26 := patchBytes b25 (sOff + AmmSlotOff.lastFeedPrice.toNat) (u64ToLeBytes 1_000_000)
  let b27 := patchBytes b26 (sOff + AmmSlotOff.flowEwmaBiased.toNat) (u32ToLeBytes FLOW_ZERO.toUInt32)
  let b28 := patchBytes b27 (sOff + AmmSlotOff.minMm.toNat) (u64ToLeBytes 100)
  ⟨aCtxKey, aPid, 1, ⟨⟨b28⟩⟩, false⟩

def mkAmmPflAcct (cap : UInt64 := 10_000_000) : ChainAcct :=
  let b0 := List.replicate PflOff.size.toNat 0
  let b1 := patchBytes b0 PflOff.magic.toNat (u32ToLeBytes MAGIC_PORTFOLIO)
  let b2 := patchBytes b1 PflOff.dex.toNat (pubkeyToBytes aDexKey)
  let b3 := patchBytes b2 PflOff.owner.toNat (pubkeyToBytes aOwnerKey)
  let b4 := patchBytes b3 PflOff.capital.toNat (u64ToLeBytes cap)
  let b5 := patchBytes b4 PflOff.matcherCtx.toNat (pubkeyToBytes aCtxKey)
  ⟨aPflKey, aPercKey, 1, ⟨⟨b5⟩⟩, false⟩

def mkAmmPflAcctWithLeg (cap : UInt64 := 10_000_000) (side : UInt8 := SIDE_LONG)
    (mid : UInt64 := 1) (rawBasis : UInt64 := 50_000) (refreshSlot : UInt64 := 10) : ChainAcct :=
  let b0 := (mkAmmPflAcct cap).data.data.toList
  let base := PflOff.headerSize.toNat
  let b1 := patchBytes b0 (base + LegOff.active.toNat) [1]
  let b2 := patchBytes b1 (base + LegOff.side.toNat) [side]
  let b3 := patchBytes b2 (base + LegOff.bankruptMark.toNat) [0]
  let b4 := patchBytes b3 (base + LegOff.postOracle.toNat) [1]
  let b5 := patchBytes b4 (base + LegOff.marketId.toNat) (u64ToLeBytes mid)
  let b6 := patchBytes b5 (base + LegOff.rawBasis.toNat) (u64ToLeBytes rawBasis)
  let b7 := patchBytes b6 (base + LegOff.lastRefreshSlot.toNat) (u64ToLeBytes refreshSlot)
  ⟨aPflKey, aPercKey, 1, ⟨⟨b7⟩⟩, false⟩

def mkAmmPercProgAcct : ChainAcct :=
  ⟨aPercKey, ⟨0, 0, 0, 0⟩, 1, ⟨⟨[1]⟩⟩, true⟩

def mkAmmFeedAcct (price conf pubSlot : UInt64) : ChainAcct :=
  let b0 := List.replicate FeedOff.size.toNat 0
  let b1 := patchBytes b0 FeedOff.magic.toNat (u32ToLeBytes MAGIC_FEED)
  let b2 := patchBytes b1 FeedOff.price.toNat (u64ToLeBytes price)
  let b3 := patchBytes b2 FeedOff.conf.toNat (u64ToLeBytes conf)
  let b4 := patchBytes b3 FeedOff.publishSlot.toNat (u64ToLeBytes pubSlot)
  ⟨aFeedKey, aFeedOwn, 1, ⟨⟨b4⟩⟩, false⟩

def mkAmmMktAcct : ChainAcct :=
  let b0 := List.replicate MktOff.size.toNat 0
  let b1 := patchBytes b0 MktOff.magic.toNat (u32ToLeBytes MAGIC_MARKET)
  let b2 := patchBytes b1 MktOff.status.toNat [STATUS_ACTIVE]
  let b3 := patchBytes b2 MktOff.dex.toNat (pubkeyToBytes aDexKey)
  let b4 := patchBytes b3 MktOff.oracleAuth.toNat aOracPdaBytes
  let b5 := patchBytes b4 MktOff.marketId.toNat (u64ToLeBytes 1)
  let b6 := patchBytes b5 MktOff.markPrice.toNat (u64ToLeBytes 1_000_000)
  let b7 := patchBytes b6 MktOff.imBps.toNat (u64ToLeBytes 500)
  let b8 := patchBytes b7 MktOff.minMm.toNat (u64ToLeBytes 100)
  let b9 := patchBytes b8 MktOff.tradeFeeBps.toNat (u64ToLeBytes 5)
  ⟨aMktKey, aPercKey, 1, ⟨⟨b9⟩⟩, false⟩

def mkAmmAdpAcct (alphaBps : UInt64 := 0) (flags : UInt8 := 0) : ChainAcct :=
  let size := if flags == FLAG_HYBRID_AH then AdpOff.hybridSize else AdpOff.size
  let b0 := List.replicate size.toNat 0
  let b1 := patchBytes b0 AdpOff.magic.toNat (u32ToLeBytes MAGIC_ADAPTER)
  let b2 := patchBytes b1 AdpOff.pdaBump.toNat [255, FEED_CUSTOM, 0, flags]
  let b3 := patchBytes b2 AdpOff.percProg.toNat (pubkeyToBytes aPercKey)
  let b4 := patchBytes b3 AdpOff.market.toNat (pubkeyToBytes aMktKey)
  let b5 := patchBytes b4 AdpOff.feedAccount.toNat (pubkeyToBytes aFeedKey)
  let b6 := patchBytes b5 AdpOff.feedOwner.toNat (pubkeyToBytes aFeedOwn)
  let b7 := patchBytes b6 AdpOff.ewmaAlphaBps.toNat (u64ToLeBytes alphaBps)
  ⟨aAdpKey, aAdpOwn, 1, ⟨⟨b7⟩⟩, false⟩

def initAmmIx (cooldown : UInt64 := 50) : ByteArray :=
  let hdr := [0, 0, 1, 0] ++
    u64ToLeBytes 50 ++ u64ToLeBytes 20 ++ u64ToLeBytes 30 ++
    u64ToLeBytes 20 ++ u64ToLeBytes 10_000 ++ u64ToLeBytes 10_000 ++
    u16ToLeBytes 0 ++ u16ToLeBytes 0 ++ u16ToLeBytes 0 ++
    u16ToLeBytes 0 ++ u16ToLeBytes 0 ++ u16ToLeBytes 0
  let desc := [FEED_CUSTOM, 0, 0, 0, 0, 0, 0, 0] ++
    u64ToLeBytes 1 ++ u64ToLeBytes 1_000_000 ++ u64ToLeBytes 500_000 ++
    u64ToLeBytes 20 ++ u64ToLeBytes 200 ++ List.replicate 32 0
  ⟨⟨hdr ++ desc ++ u64ToLeBytes cooldown⟩⟩

def quoteAmmIx1 (reqSeq : UInt64) (mode side ramp : UInt8)
    (mid maxQty takerLim markP maxMove : UInt64) : ByteArray :=
  ⟨#[2, 1] ++ (List.replicate 22 0).toArray ++ (u64ToLeBytes reqSeq).toArray ++
    #[mode, side, ramp, 0, 0, 0, 0, 0] ++
    (u64ToLeBytes mid).toArray ++ (u64ToLeBytes maxQty).toArray ++
    (u64ToLeBytes takerLim).toArray ++ (u64ToLeBytes markP).toArray ++
    (u64ToLeBytes maxMove).toArray⟩

def aInitMetas : List TxAccMeta :=
  [⟨aCtxKey, true⟩, ⟨aPflKey, false⟩, ⟨aPercKey, false⟩,
   ⟨aFeedKey, false⟩, ⟨aMktKey, false⟩, ⟨aAdpKey, false⟩]
def aQuoteMetas : List TxAccMeta :=
  [⟨aCtxKey, true⟩, ⟨aFeedKey, false⟩, ⟨aPflKey, false⟩]
def aExitMetas : List TxAccMeta :=
  [⟨aCtxKey, true⟩, ⟨aPflKey, false⟩, ⟨aOwnerKey, false⟩]

private def runAEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.OracleAmmMatcher.entrypoint ACC_MEM_LO (serializeTx c ms sg ix aPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

-- Op 0 happy: InitOracleAmm pins lpPfl, percProg, dex, PDA-authenticated feed & cooldown.
#guard
  let c := WitnessAuto.mkChain 10
    [mkFreshAmmCtx, mkAmmPflAcct, mkAmmPercProgAcct, mkAmmFeedAcct 1_000_000 0 10,
     mkAmmMktAcct, mkAmmAdpAcct]
  let (rc, c') := runAEntry c aInitMetas [aCtxKey] (initAmmIx 50)
  match c'.accts aCtxKey with
  | some a =>
    let v := readAmmCtx a.data
    rc == 0 && v.ret.magic == MAGIC_MRET && v.lpPfl == aPflKey &&
      v.percolatorProg == aPercKey && v.dex == aDexKey && v.allowedCount == 1 &&
      v.cooldownSlots == 50 && v.startSlot == 10 && v.exitRequestSlot == 0
  | none => false

-- Op 0 adapter smoothing (#372, #375): the same transaction passes with `ewmaAlphaBps == 0` and no
-- flags, and fails `OErr.feedMismatch` with `ewmaAlphaBps == 2000` or with `FLAG_HYBRID_AH`.
#guard
  let run (alphaBps : UInt64) (flags : UInt8 := 0) : UInt64 :=
    let c := WitnessAuto.mkChain 10
      [mkFreshAmmCtx, mkAmmPflAcct, mkAmmPercProgAcct, mkAmmFeedAcct 1_000_000 0 10,
       mkAmmMktAcct, mkAmmAdpAcct alphaBps flags]
    (runAEntry c aInitMetas [aCtxKey] (initAmmIx 50)).1
  run 0 == 0 && run 2000 == OErr.feedMismatch && run 0 FLAG_HYBRID_AH == OErr.feedMismatch

-- Op 0 rejects missing ctx signer.
#guard
  let c := WitnessAuto.mkChain 10
    [mkFreshAmmCtx, mkAmmPflAcct, mkAmmPercProgAcct, mkAmmFeedAcct 1_000_000 0 10,
     mkAmmMktAcct, mkAmmAdpAcct]
  (runAEntry c aInitMetas [] (initAmmIx 50)).1 == Err.missingRequiredSignature

-- Op 2 happy: OracleAmmQuote returns bounded Ask >= markP and exact MatcherReturn header.
#guard
  let c := WitnessAuto.mkChain 10
    [mkInitAmmCtx 0 50 0 0, mkAmmFeedAcct 1_000_000 0 10, mkAmmPflAcct 10_000_000]
  let ix := quoteAmmIx1 99 0 1 0 1 100_000 0 1_000_000 500
  let (rc, c') := runAEntry c aQuoteMetas [] ix
  match c'.accts aCtxKey with
  | some a =>
    let v := readAmmCtx a.data
    rc == 0 && v.ret == ⟨MAGIC_MRET, 0, 99⟩ &&
      readQuotePrice a.data 0 >= 1_000_000 && readQuoteQty a.data 0 == 100_000
  | none => false

-- Op 2 happy (reducing / non-flat): reducing AMM long leg (50_000) with mode=1, paused=1,
-- maxQty=100_000 caps fillQty strictly at ammInv=50_000 and writes exact MatcherReturn header.
#guard
  let c := WitnessAuto.mkChain 10
    [mkInitAmmCtx 1 50 0 0, mkAmmFeedAcct 1_000_000 0 10,
     mkAmmPflAcctWithLeg 10_000_000 SIDE_LONG 1 50_000 10]
  let ix := quoteAmmIx1 100 1 0 0 1 100_000 0 1_000_000 500
  let (rc, c') := runAEntry c aQuoteMetas [] ix
  match c'.accts aCtxKey with
  | some a =>
    let v := readAmmCtx a.data
    rc == 0 && v.ret == ⟨MAGIC_MRET, 0, 100⟩ &&
      0 < readQuotePrice a.data 0 && readQuotePrice a.data 0 <= MAX_PRICE &&
      readQuoteQty a.data 0 == 50_000
  | none => false

-- Op 2 rejects k != 1.
#guard
  let c := WitnessAuto.mkChain 10
    [mkInitAmmCtx 0 50 0 0, mkAmmFeedAcct 1_000_000 0 10, mkAmmPflAcct 10_000_000]
  let ix : ByteArray := ⟨#[2, 2] ++ (List.replicate 78 0).toArray⟩
  (runAEntry c aQuoteMetas [] ix).1 == PErr.invalidParams

-- Op 3 happy: RequestAmmExit sets exitRequestSlot = 10, exitUnlockSlot = 60, accrues slots.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitAmmCtx 0 50 0 0, mkAmmPflAcct]
  let (rc, c') := runAEntry c aExitMetas [aOwnerKey] ⟨#[3]⟩
  match c'.accts aCtxKey with
  | some a =>
    let v := readAmmCtx a.data
    rc == 0 && v.exitRequestSlot == 10 && v.exitUnlockSlot == 60 && v.cumActiveSlots == 5
  | none => false

-- Op 3 rejects unsigned lpOwner.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitAmmCtx 0 50 0 0, mkAmmPflAcct]
  (runAEntry c aExitMetas [] ⟨#[3]⟩).1 == Err.missingRequiredSignature

-- Op 4 happy: CancelAmmExit clears pending exit and resets startSlot = 20.
#guard
  let c := WitnessAuto.mkChain 20 [mkInitAmmCtx 0 50 10 60, mkAmmPflAcct]
  let (rc, c') := runAEntry c aExitMetas [aOwnerKey] ⟨#[4]⟩
  match c'.accts aCtxKey with
  | some a =>
    let v := readAmmCtx a.data
    rc == 0 && v.exitRequestSlot == 0 && v.exitUnlockSlot == 0 && v.startSlot == 20
  | none => false

-- Op 4 rejects when no exit is pending.
#guard
  let c := WitnessAuto.mkChain 20 [mkInitAmmCtx 0 50 0 0, mkAmmPflAcct]
  (runAEntry c aExitMetas [aOwnerKey] ⟨#[4]⟩).1 == AErr.exitNotPending

-- Retired Op 1 and unknown Op 5 rejected.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitAmmCtx]
  (runAEntry c aExitMetas [aOwnerKey] ⟨#[1]⟩).1 == PErr.invalidInstruction

#guard
  let c := WitnessAuto.mkChain 10 [mkInitAmmCtx]
  (runAEntry c aExitMetas [aOwnerKey] ⟨#[5]⟩).1 == PErr.invalidInstruction

end Percolator.Matchers.Abi
