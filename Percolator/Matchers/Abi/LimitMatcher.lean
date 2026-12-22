import Percolator.Matchers.Audit.LimitMatcher
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Matchers.Abi.LimitMatcher

Canonical fixtures and executable `#guard` ABI tests directly exercising REAL compiled
`Percolator.LimitMatcher.entrypoint` on serialized Solana transactions across Ops 0..5
and unknown opcodes.
-/
namespace Percolator.Matchers.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.LimitMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

abbrev lPid      : Pubkey := ⟨210, 0, 0, 0⟩
abbrev lCtxKey   : Pubkey := ⟨211, 0, 0, 0⟩
abbrev lOwnerKey : Pubkey := ⟨212, 0, 0, 0⟩
abbrev lPercKey  : Pubkey := ⟨213, 0, 0, 0⟩
abbrev lDexKey   : Pubkey := ⟨214, 0, 0, 0⟩
abbrev lPflKey   : Pubkey := ⟨215, 0, 0, 0⟩
abbrev lMktKey   : Pubkey := ⟨216, 0, 0, 0⟩
abbrev lOtherKey : Pubkey := ⟨217, 0, 0, 0⟩

def patchBytes (buf : List UInt8) (off : Nat) (val : List UInt8) : List UInt8 :=
  buf.take off ++ val ++ buf.drop (off + val.length)

def mkFreshLimitCtx : ChainAcct :=
  ⟨lCtxKey, lPid, 1, ⟨⟨List.replicate BookOff.size.toNat 0⟩⟩, false⟩

def mkInitLimitCtx (paused : UInt8 := 0) : ChainAcct :=
  let b0 := List.replicate BookOff.size.toNat 0
  let b1 := patchBytes b0 BookOff.magic.toNat (u32ToLeBytes MAGIC_MRET)
  let b2 := patchBytes b1 BookOff.owner.toNat (pubkeyToBytes lOwnerKey)
  let b3 := patchBytes b2 BookOff.percolatorProg.toNat (pubkeyToBytes lPercKey)
  let b4 := patchBytes b3 BookOff.dex.toNat (pubkeyToBytes lDexKey)
  let b5 := patchBytes b4 BookOff.paused.toNat [paused]
  ⟨lCtxKey, lPid, 1, ⟨⟨b5⟩⟩, false⟩

def mkLimitCtxWithSlot (slot : Nat) (otype makerIsBuy flags oco : UInt8)
    (mid limP trigP remQ expiry paramA : UInt64) (paused : UInt8 := 0) : ChainAcct :=
  let base := BookOff.ordersBase.toNat + slot * BookOff.orderStride.toNat
  let b0 := (mkInitLimitCtx paused).data.data.toList
  let b1 := patchBytes b0 (base + OrdOff.active.toNat) [1, otype, makerIsBuy, flags, oco]
  let b2 := patchBytes b1 (base + OrdOff.marketId.toNat) (u64ToLeBytes mid)
  let b3 := patchBytes b2 (base + OrdOff.limitPrice.toNat) (u64ToLeBytes limP)
  let b4 := patchBytes b3 (base + OrdOff.triggerPrice.toNat) (u64ToLeBytes trigP)
  let b5 := patchBytes b4 (base + OrdOff.remainingQty.toNat) (u64ToLeBytes remQ)
  let b6 := patchBytes b5 (base + OrdOff.expirySlot.toNat) (u64ToLeBytes expiry)
  let b7 := patchBytes b6 (base + OrdOff.paramA.toNat) (u64ToLeBytes paramA)
  ⟨lCtxKey, lPid, 1, ⟨⟨b7⟩⟩, false⟩

def mkLimitDexAcct : ChainAcct :=
  let b0 := List.replicate DexOff.size.toNat 0
  let b1 := patchBytes b0 DexOff.magic.toNat (u32ToLeBytes MAGIC_DEX)
  ⟨lDexKey, lPercKey, 1, ⟨⟨b1⟩⟩, false⟩

def mkLimitPflAcct : ChainAcct :=
  let b0 := List.replicate PflOff.size.toNat 0
  let b1 := patchBytes b0 PflOff.magic.toNat (u32ToLeBytes MAGIC_PORTFOLIO)
  let b2 := patchBytes b1 PflOff.dex.toNat (pubkeyToBytes lDexKey)
  let b3 := patchBytes b2 PflOff.owner.toNat (pubkeyToBytes lOwnerKey)
  let b4 := patchBytes b3 PflOff.matcherCtx.toNat (pubkeyToBytes lCtxKey)
  ⟨lPflKey, lPercKey, 1, ⟨⟨b4⟩⟩, false⟩

def mkLimitMktAcct (status : UInt8 := STATUS_ACTIVE) (mid markP lastOrac maxStale : UInt64 := 1) :
    ChainAcct :=
  let b0 := List.replicate MktOff.size.toNat 0
  let b1 := patchBytes b0 MktOff.magic.toNat (u32ToLeBytes MAGIC_MARKET)
  let b2 := patchBytes b1 MktOff.status.toNat [status]
  let b3 := patchBytes b2 MktOff.dex.toNat (pubkeyToBytes lDexKey)
  let b4 := patchBytes b3 MktOff.marketId.toNat (u64ToLeBytes mid)
  let b5 := patchBytes b4 MktOff.lastOracleSlot.toNat (u64ToLeBytes lastOrac)
  let b6 := patchBytes b5 MktOff.markPrice.toNat (u64ToLeBytes markP)
  let b7 := patchBytes b6 MktOff.maxStaleness.toNat (u64ToLeBytes maxStale)
  ⟨lMktKey, lPercKey, 1, ⟨⟨b7⟩⟩, false⟩

/-- Canonical `Sysvar1nstructions` account authorizing top-level `Percolator::TradeWithMatcher`
    targeting `(lDexKey, lPflKey, lCtxKey)` under `lPercKey`. -/
def mkLimitSysvarIxAcct : ChainAcct :=
  let b0 := List.replicate 330 0
  let b1 := patchBytes b0 0 [1, 0, 4, 0]       -- numIxs = 1, ixStart[0] = 4
  let b2 := patchBytes b1 4 [8, 0]             -- numAccs = 8 (accBytes = 264)
  let b3 := patchBytes b2 (4 + 3) (pubkeyToBytes lDexKey)
  let b4 := patchBytes b3 (4 + 102) (pubkeyToBytes lPflKey)
  let b5 := patchBytes b4 (4 + 168) (pubkeyToBytes lCtxKey)
  let b6 := patchBytes b5 (4 + 2 + 264) (pubkeyToBytes lPercKey)
  let b7 := patchBytes b6 (4 + 34 + 264) [20, 0, IxOp.tradeWithMatcher]
  ⟨sysvarIxPubkey, ⟨0, 0, 0, 0⟩, 1, ⟨⟨b7⟩⟩, false⟩

def placeOrderIx (slot otype makerIsBuy flags oco : UInt8)
    (mid limP trigP remQ expiry paramA : UInt64) : ByteArray :=
  ⟨#[1, slot, otype, makerIsBuy, flags, oco] ++
    (u64ToLeBytes mid).toArray ++ (u64ToLeBytes limP).toArray ++
    (u64ToLeBytes trigP).toArray ++ (u64ToLeBytes remQ).toArray ++
    (u64ToLeBytes expiry).toArray ++ (u64ToLeBytes paramA).toArray⟩

def fillOrdersIx1 (curSlot reqSeq : UInt64) (mode side rFlags : UInt8)
    (mid maxQty takerLim markP maxMove : UInt64) : ByteArray :=
  ⟨#[2, 1] ++ (List.replicate 14 0).toArray ++
    (u64ToLeBytes curSlot).toArray ++ (u64ToLeBytes reqSeq).toArray ++
    #[mode, side, rFlags, 0, 0, 0, 0, 0] ++
    (u64ToLeBytes mid).toArray ++ (u64ToLeBytes maxQty).toArray ++
    (u64ToLeBytes takerLim).toArray ++ (u64ToLeBytes markP).toArray ++
    (u64ToLeBytes maxMove).toArray⟩

def lInitMetas : List TxAccMeta :=
  [⟨lCtxKey, true⟩, ⟨lOwnerKey, false⟩, ⟨lPercKey, false⟩, ⟨lDexKey, false⟩]
def lOwnMetas : List TxAccMeta := [⟨lCtxKey, true⟩, ⟨lOwnerKey, false⟩]
def lFillMetas : List TxAccMeta :=
  [⟨lCtxKey, true⟩, ⟨sysvarIxPubkey, false⟩, ⟨lPflKey, false⟩]
def lCrankMetas : List TxAccMeta := [⟨lCtxKey, true⟩, ⟨lMktKey, false⟩]

private def runLEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.LimitMatcher.entrypoint ACC_MEM_LO (serializeTx c ms sg ix lPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

-- Op 0 happy: InitBook co-signed pins owner, percolatorProg, dex.
#guard
  let c := WitnessAuto.mkChain 10 [mkFreshLimitCtx, mkLimitDexAcct]
  let (rc, c') := runLEntry c lInitMetas [lCtxKey, lOwnerKey] ⟨#[0]⟩
  match c'.accts lCtxKey with
  | some a =>
    let v := readLimitBook a.data
    rc == 0 && v.ret.magic == MAGIC_MRET && v.owner == lOwnerKey &&
      v.percolatorProg == lPercKey && v.dex == lDexKey &&
      (readOrderSlot a.data 0).active == 0
  | none => false

-- Op 0 rejects missing ctx signer.
#guard
  let c := WitnessAuto.mkChain 10 [mkFreshLimitCtx, mkLimitDexAcct]
  (runLEntry c lInitMetas [lOwnerKey] ⟨#[0]⟩).1 == Err.missingRequiredSignature

-- Op 1 happy: PlaceOrder writes slot 0 active and masks off internal triggered bit (0x20).
#guard
  let c := WitnessAuto.mkChain 10 [mkInitLimitCtx]
  let ix := placeOrderIx 0 OrdType.limit 0 0x20 OCO_NONE 1 1_000_000 0 500 0 0
  let (rc, c') := runLEntry c lOwnMetas [lOwnerKey] ix
  match c'.accts lCtxKey with
  | some a =>
    let s := readOrderSlot a.data 0
    rc == 0 && s.active == 1 && s.orderType == OrdType.limit &&
      (s.flags &&& OrdFlag.triggered) == 0 && s.marketId == 1 &&
      s.limitPrice == 1_000_000 && s.remainingQty == 500
  | none => false

-- Op 1 rejects unsigned.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitLimitCtx]
  (runLEntry c lOwnMetas [] (placeOrderIx 0 OrdType.limit 0 0 OCO_NONE 1 1_000_000 0 500 0 0)).1 ==
    Err.missingRequiredSignature

-- Op 2 happy: FillOrders authenticates Sysvar1nstructions + lpPfl and fills resting sell order.
#guard
  let ctxA := mkLimitCtxWithSlot 0 OrdType.limit 0 0 OCO_NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA, mkLimitSysvarIxAcct, mkLimitPflAcct]
  let ix := fillOrdersIx1 10 77 0 1 0 1 300 1_000_000 1_000_000 500
  let (rc, c') := runLEntry c lFillMetas [] ix
  match c'.accts lCtxKey with
  | some a =>
    let v := readLimitBook a.data
    let s := readOrderSlot a.data 0
    rc == 0 && v.ret == ⟨MAGIC_MRET, 0, 77⟩ &&
      readQuotePrice a.data 0 == 1_000_000 && readQuoteQty a.data 0 == 300 &&
      s.remainingQty == 200
  | none => false

-- Op 2 rejects wrong sysvar key.
#guard
  let ctxA := mkLimitCtxWithSlot 0 OrdType.limit 0 0 OCO_NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA, mkLimitPflAcct]
  let ix := fillOrdersIx1 10 77 0 1 0 1 300 1_000_000 1_000_000 500
  (runLEntry c [⟨lCtxKey, true⟩, ⟨lOtherKey, false⟩, ⟨lPflKey, false⟩] [] ix).1 == LErr.badSysvar

-- Op 3 & Op 4 happy: CancelOrder and CancelAll clear active slots.
#guard
  let ctxA := mkLimitCtxWithSlot 2 OrdType.limit 0 0 OCO_NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA]
  let (rc, c') := runLEntry c lOwnMetas [lOwnerKey] ⟨#[3, 2]⟩
  match c'.accts lCtxKey with
  | some a => rc == 0 && (readOrderSlot a.data 2).active == 0
  | none => false

#guard
  let ctxA := mkLimitCtxWithSlot 2 OrdType.limit 0 0 OCO_NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA]
  let (rc, c') := runLEntry c lOwnMetas [lOwnerKey] ⟨#[4]⟩
  match c'.accts lCtxKey with
  | some a => rc == 0 && (readOrderSlot a.data 2).active == 0
  | none => false

-- Op 5 happy: CrankTrailing ratchets Sell trailing-stop watermark upward on fresh active market.
#guard
  let ctxA := mkLimitCtxWithSlot 0 OrdType.trailingStop 0 0 OCO_NONE 1 0 1_000_000 500 0 500
  let mktA := mkLimitMktAcct STATUS_ACTIVE 1 1_200_000 9 10
  let c := WitnessAuto.mkChain 10 [ctxA, mktA]
  let (rc, c') := runLEntry c lCrankMetas [] ⟨#[5, 0]⟩
  match c'.accts lCtxKey with
  | some a => rc == 0 && (readOrderSlot a.data 0).triggerPrice == 1_200_000
  | none => false

-- Op 5 rejects non-active market.
#guard
  let ctxA := mkLimitCtxWithSlot 0 OrdType.trailingStop 0 0 OCO_NONE 1 0 1_000_000 500 0 500
  let mktA := mkLimitMktAcct STATUS_WINDDOWN 1 1_200_000 9 10
  let c := WitnessAuto.mkChain 10 [ctxA, mktA]
  (runLEntry c lCrankMetas [] ⟨#[5, 0]⟩).1 == PErr.invalidStatus

-- Unknown opcode >= 6 rejected.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitLimitCtx]
  (runLEntry c lOwnMetas [lOwnerKey] ⟨#[6]⟩).1 == PErr.invalidInstruction

end Percolator.Matchers.Abi
