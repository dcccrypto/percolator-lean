import Percolator.Matchers.Audit.Matcher
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Matchers.Abi.Matcher

Canonical fixtures and executable `#guard` ABI tests directly exercising REAL compiled
`Percolator.Matcher.entrypoint` on serialized Solana transactions across Ops 0, 1, 2,
and unknown opcodes.
-/
namespace Percolator.Matchers.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.Matcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

abbrev mPid      : Pubkey := ⟨200, 0, 0, 0⟩
abbrev mCtxKey   : Pubkey := ⟨201, 0, 0, 0⟩
abbrev mOwnerKey : Pubkey := ⟨202, 0, 0, 0⟩
abbrev mOtherKey : Pubkey := ⟨203, 0, 0, 0⟩

def mkFreshPropCtx : ChainAcct :=
  ⟨mCtxKey, mPid, 1, ⟨⟨List.replicate PropOff.size.toNat 0⟩⟩, false⟩

def mkInitPropCtx (paused : UInt8 := 0) (halfSp impact maxFill : UInt64 := 100)
    (mid0 : UInt64 := 1) : ChainAcct :=
  ⟨mCtxKey, mPid, 1,
    ⟨⟨u32ToLeBytes MAGIC_MRET ++ List.replicate 140 0 ++
      pubkeyToBytes mOwnerKey ++
      u64ToLeBytes halfSp ++ u64ToLeBytes impact ++ u64ToLeBytes maxFill ++
      [paused, 1, 0, 0, 0, 0, 0, 0] ++
      u64ToLeBytes mid0 ++ List.replicate 56 0⟩⟩,
    false⟩

def mkOtherAcct : ChainAcct :=
  ⟨mOtherKey, mPid, 1, ⟨⟨[0xAA, 0xBB, 0xCC, 0xDD]⟩⟩, false⟩

def initPropIx (paused : UInt8 := 0) (halfSp impact maxFill mid0 : UInt64 := 100) : ByteArray :=
  ⟨#[0, paused, 1, 0] ++
    (u64ToLeBytes halfSp).toArray ++ (u64ToLeBytes impact).toArray ++
    (u64ToLeBytes maxFill).toArray ++ (u64ToLeBytes mid0).toArray⟩

def updatePropIx (paused : UInt8) (halfSp impact maxFill : UInt64) : ByteArray :=
  ⟨#[1, paused, 0, 0] ++
    (u64ToLeBytes halfSp).toArray ++ (u64ToLeBytes impact).toArray ++
    (u64ToLeBytes maxFill).toArray⟩

def quotePropIx1 (reqSeq : UInt64) (mode side rFlags : UInt8)
    (mid maxQty takerLim markP maxMove : UInt64) : ByteArray :=
  ⟨#[2, 1] ++ (List.replicate 22 0).toArray ++ (u64ToLeBytes reqSeq).toArray ++
    #[mode, side, rFlags, 0, 0, 0, 0, 0] ++
    (u64ToLeBytes mid).toArray ++ (u64ToLeBytes maxQty).toArray ++
    (u64ToLeBytes takerLim).toArray ++ (u64ToLeBytes markP).toArray ++
    (u64ToLeBytes maxMove).toArray⟩

def mInitMetas : List TxAccMeta := [⟨mCtxKey, true⟩, ⟨mOwnerKey, false⟩]
def mQuoteMetas : List TxAccMeta := [⟨mCtxKey, true⟩]

private def runMEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.Matcher.entrypoint ACC_MEM_LO (serializeTx c ms sg ix mPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

-- Op 0 happy: co-signed InitPropAmm pins magic, owner, params, allowlist.
#guard
  let c := WitnessAuto.mkChain 10 [mkFreshPropCtx, mkOtherAcct]
  let (rc, c') := runMEntry c mInitMetas [mCtxKey, mOwnerKey] (initPropIx 0 50 20 500 7)
  match c'.accts mCtxKey with
  | some a =>
    let v := readPropCtx a.data
    rc == 0 && v.ret.magic == MAGIC_MRET && v.owner == mOwnerKey &&
      v.halfSpreadBps == 50 && v.impactBps == 20 && v.maxFillQty == 500 &&
      v.allowedCount == 1 && readPropAllowed a.data 0 == 7
  | none => false

-- Op 0 rejects missing ctx co-signer.
#guard
  let c := WitnessAuto.mkChain 10 [mkFreshPropCtx]
  (runMEntry c mInitMetas [mOwnerKey] (initPropIx 0 50 20 500 7)).1 ==
    Err.missingRequiredSignature

-- Op 1 happy: owner updates params while allowlist remains immutable.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 20 500 7]
  let (rc, c') := runMEntry c mInitMetas [mOwnerKey] (updatePropIx 1 80 10 250)
  match c'.accts mCtxKey with
  | some a =>
    let v := readPropCtx a.data
    rc == 0 && v.paused == 1 && v.halfSpreadBps == 80 && v.impactBps == 10 &&
      v.maxFillQty == 250 && v.allowedCount == 1 && readPropAllowed a.data 0 == 7
  | none => false

-- Op 1 rejects unsigned or wrong owner.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 20 500 7]
  (runMEntry c mInitMetas [] (updatePropIx 0 80 10 250)).1 == Err.missingRequiredSignature

#guard
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 20 500 7]
  (runMEntry c [⟨mCtxKey, true⟩, ⟨mOtherKey, false⟩] [mOtherKey]
    (updatePropIx 0 80 10 250)).1 == PErr.ownerMismatch

-- Op 2 happy: 1-leg Buy quote at Ask >= markP within maxMove, exact MatcherReturn header.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 0 500 7]
  let ix := quotePropIx1 42 0 1 0 7 300 0 1_000_000 500
  let (rc, c') := runMEntry c mQuoteMetas [] ix
  match c'.accts mCtxKey with
  | some a =>
    let v := readPropCtx a.data
    rc == 0 && v.ret == ⟨MAGIC_MRET, 0, 42⟩ &&
      readQuotePrice a.data 0 == 1_005_000 && readQuoteQty a.data 0 == 300
  | none => false

-- Op 2 rejects paused, unlisted market, and stale mark flag.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 1 50 0 500 7]
  (runMEntry c mQuoteMetas [] (quotePropIx1 42 0 1 0 7 300 0 1_000_000 500)).1 == MErr.paused

#guard
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 0 500 7]
  (runMEntry c mQuoteMetas [] (quotePropIx1 42 0 1 0 99 300 0 1_000_000 500)).1 ==
    MErr.marketNotAllowed

#guard
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 0 500 7]
  (runMEntry c mQuoteMetas [] (quotePropIx1 42 0 1 1 7 300 0 1_000_000 500)).1 == PErr.oracleStale

-- Unknown opcode >= 3 rejected.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 0 500 7]
  (runMEntry c mQuoteMetas [] ⟨#[3]⟩).1 == PErr.invalidInstruction

end Percolator.Matchers.Abi
