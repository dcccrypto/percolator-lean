import Percolator.Core.Audit.TradeAndLiq
import Percolator.Core.Dispatch
import Percolator.Core.Abi.Fixtures
import LeanSVM.Svm.WitnessKit

/-!
# Percolator.Core.Abi.TradeAndLiq

Executable `#guard` ABI cases directly exercising REAL compiled
`Percolator.Core.entrypoint` (and `serializeTx` / `commitTx`) on serialized
Solana transactions:
- Op 10 (`IxOp.refreshLeg`): active-market leg refresh → `0` + updated `lastRefreshSlot`,
  resolved market → `PErr.invalidStatus`, invalid `optFlag = 1` → `PErr.invalidParams`.
- Op 11 (`IxOp.trade`): signed bilateral reduce trade → `0` + updated `oiLong`/`activeLegs`,
  unsigned short counterparty → `Err.missingRequiredSignature`,
  aliased portfolios (`pflL = pflS`) → `PErr.aliasedAccounts`.
- Op 23 (`IxOp.tradeWithMatcher`): signed taker + matcher CPI stub → `0` + updated
  `oiLong`/`activeLegs`, unsigned taker → `Err.missingRequiredSignature`,
  mismatched `matcherCtx` → `PErr.invalidMatcher`,
  aliased portfolios (`takerPfl = lpPfl`) → `PErr.aliasedAccounts`.
-/
namespace Percolator.Core.Abi

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl

private abbrev tlPid : Pubkey := ⟨1, 0, 0, 0⟩
private abbrev tlDexKey : Pubkey := ⟨10, 0, 0, 0⟩
private abbrev tlMktKey : Pubkey := ⟨11, 0, 0, 0⟩
private abbrev tlPflLKey : Pubkey := ⟨12, 0, 0, 0⟩
private abbrev tlOwnLKey : Pubkey := ⟨13, 0, 0, 0⟩
private abbrev tlPflSKey : Pubkey := ⟨14, 0, 0, 0⟩
private abbrev tlOwnSKey : Pubkey := ⟨15, 0, 0, 0⟩

private def tlDexAcct : ChainAcct :=
  ⟨tlDexKey, tlPid, 1, patchFieldList Dex.size.toNat
    [(0, [0x50, 0x44, 0x45, 0x58]), (88, u64ToLeBytes 100), (96, u64ToLeBytes 90),
     (112, u64ToLeBytes 10)], false⟩

private def tlRefreshMktAcct (status : UInt8) : ChainAcct :=
  ⟨tlMktKey, tlPid, 1, patchFieldList Market.size.toNat
    [(0, [0x4D, 0x4B, 0x54, 0x50, status]), (8, u64ToLeBytes 7),
     (16, pubkeyToBytes tlDexKey), (80, u64ToLeBytes 100),
     (176, u64ToLeBytes 10), (192, u64ToLeBytes 10),
     (224, u64ToLeBytes 1), (272, u64ToLeBytes 1),
     (280, u64ToLeBytes 1), (288, u64ToLeBytes 1)], false⟩

private def tlRefreshPflAcct : ChainAcct :=
  ⟨tlPflLKey, tlPid, 1, patchFieldList PflOff.size.toNat
    [(0, [0x50, 0x46, 0x4C, 0x4F]), (24, pubkeyToBytes tlDexKey),
     (144, [1, 1]), (152, u64ToLeBytes 7), (160, pubkeyToBytes tlMktKey),
     (192, u64ToLeBytes 1)], false⟩

private def runEntryIx (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg ix tlPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Op 10 (`IxOp.refreshLeg`) Real Entrypoint `#guard`s -/

-- Happy Op 10 refresh stamps `lastRefreshSlot = c.slot`
#guard
  let c := WitnessAuto.mkChain 5 [tlDexAcct, tlRefreshMktAcct STATUS_ACTIVE, tlRefreshPflAcct]
  let ms := refreshLegMetas tlDexKey tlMktKey tlPflLKey
  let (rc, c') := runEntryIx c ms [] refreshLegIx
  match c'.accts tlPflLKey with
  | some p => rc == 0 && (Percolator.Core.Impl.legAt p.data 0).lastRefreshSlot == 5
  | none => false

-- Resolved market Op 10 rejected with `PErr.invalidStatus`
#guard
  let c := WitnessAuto.mkChain 5 [tlDexAcct, tlRefreshMktAcct STATUS_RESOLVED, tlRefreshPflAcct]
  let ms := refreshLegMetas tlDexKey tlMktKey tlPflLKey
  (runEntryIx c ms [] refreshLegIx).1 == PErr.invalidStatus

-- Invalid `optFlag = 1` Op 10 rejected with `PErr.invalidParams`
#guard
  let c := WitnessAuto.mkChain 5 [tlDexAcct, tlRefreshMktAcct STATUS_ACTIVE, tlRefreshPflAcct]
  let ms := refreshLegMetas tlDexKey tlMktKey tlPflLKey
  (runEntryIx c ms [] (refreshLegFlagIx 1)).1 == PErr.invalidParams

/-! ### Op 11 (`IxOp.trade`) Real Entrypoint `#guard`s -/

private def tlTradeMktAcct : ChainAcct :=
  ⟨tlMktKey, tlPid, 1, patchFieldList Market.size.toNat
    [(0, [0x4D, 0x4B, 0x54, 0x50, STATUS_ACTIVE]), (8, u64ToLeBytes 7),
     (16, pubkeyToBytes tlDexKey), (80, u64ToLeBytes 100), (88, u64ToLeBytes 1),
     (112, u64ToLeBytes 10), (144, u64ToLeBytes 10), (208, u64ToLeBytes 2),
     (216, u64ToLeBytes 2), (224, u64ToLeBytes 2), (232, u64ToLeBytes 2),
     (240, u64ToLeBytes ADL_ONE), (248, u64ToLeBytes ADL_ONE),
     (288, u64ToLeBytes 3)], false⟩

private def tlTradePflAcct (key owner : Pubkey) (side : UInt8) (rawB : UInt64) : ChainAcct :=
  ⟨key, tlPid, 1, patchFieldList PflOff.size.toNat
    [(0, [0x50, 0x46, 0x4C, 0x4F, 1]), (24, pubkeyToBytes tlDexKey),
     (56, pubkeyToBytes owner), (88, u64ToLeBytes 40),
     (144, [1, side]), (152, u64ToLeBytes 7), (160, pubkeyToBytes tlMktKey),
     (192, u64ToLeBytes rawB)], false⟩

private def tlTradeChain : Chain :=
  WitnessAuto.mkChain 1
    [tlDexAcct, tlTradeMktAcct,
     tlTradePflAcct tlPflLKey tlOwnLKey SIDE_LONG 2,
     tlTradePflAcct tlPflSKey tlOwnSKey SIDE_SHORT 1]

-- Happy signed bilateral Op 11 partial reduce updates `oiLong` (2 → 1) and `activeLegs` (3 → 2)
#guard
  let ms := tradeMetas tlDexKey tlMktKey tlPflLKey tlOwnLKey tlPflSKey tlOwnSKey
  let (rc, c') := runEntryIx tlTradeChain ms [tlOwnLKey, tlOwnSKey] (tradeIx 1 1 200)
  match c'.accts tlMktKey with
  | some m => rc == 0 && (Market.readBytes m.data).oiLong == 1 && (Market.readBytes m.data).activeLegs == 2
  | none => false

-- Missing short owner signature rejected with `Err.missingRequiredSignature`
#guard
  let ms := tradeMetas tlDexKey tlMktKey tlPflLKey tlOwnLKey tlPflSKey tlOwnSKey
  (runEntryIx tlTradeChain ms [tlOwnLKey] (tradeIx 1 1 200)).1 == Err.missingRequiredSignature

-- Aliased portfolios (`pflL = pflS`) rejected with `PErr.aliasedAccounts`
#guard
  let ms := tradeMetas tlDexKey tlMktKey tlPflLKey tlOwnLKey tlPflLKey tlOwnLKey
  (runEntryIx tlTradeChain ms [tlOwnLKey] (tradeIx 1 1 200)).1 == PErr.aliasedAccounts

/-! ### Op 23 (`IxOp.tradeWithMatcher`) Real Entrypoint `#guard`s -/

private abbrev tlMatcherProgKey : Pubkey := ⟨20, 0, 0, 0⟩
private abbrev tlMatcherCtxKey : Pubkey := ⟨21, 0, 0, 0⟩

private def tlMatcherProgAcct : ChainAcct :=
  ⟨tlMatcherProgKey, Pubkey.zero, 1, ByteArray.empty, true⟩

private def tlMatcherCtxAcct : ChainAcct :=
  ⟨tlMatcherCtxKey, tlMatcherProgKey, 1, mkZeroBytes 32, false⟩

private def tlMatcherLpPflAcct : ChainAcct :=
  ⟨tlPflSKey, tlPid, 1, patchFieldList PflOff.size.toNat
    [(0, [0x50, 0x46, 0x4C, 0x4F, 1]), (24, pubkeyToBytes tlDexKey),
     (56, pubkeyToBytes tlOwnSKey), (88, u64ToLeBytes 40),
     (112, pubkeyToBytes tlMatcherCtxKey),
     (144, [1, SIDE_SHORT]), (152, u64ToLeBytes 7), (160, pubkeyToBytes tlMktKey),
     (192, u64ToLeBytes 1)], false⟩

private def tlMatcherRetBytes : ByteArray :=
  patchFieldList 32
    [(0, u32ToLeBytes MAGIC_MRET), (8, u64ToLeBytes 1),
     (16, u64ToLeBytes 200), (24, u64ToLeBytes 1)]

private def tlMatcherStub : VerifyCpiHandler := fun mem inv =>
  match inv.infos with
  | info :: _ =>
    let p := info.dataPtr
    (0, fun a =>
      if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 32 then
        byteArrayRead tlMatcherRetBytes (a.toNat - p.toNat)
      else mem a)
  | [] => (1, mem)

private def runEntryIxWithCpi (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) : UInt64 × Chain :=
  let (rc, post) :=
    Percolator.Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c ms sg ix tlPid hCpi)
  (rc, if rc == 0 then commitTx c ms sg post else c)

private def tlMatcherChain : Chain :=
  WitnessAuto.mkChain 1
    [tlDexAcct, tlTradeMktAcct,
     tlTradePflAcct tlPflLKey tlOwnLKey SIDE_LONG 2,
     tlMatcherLpPflAcct, tlMatcherProgAcct, tlMatcherCtxAcct]

-- Happy Op 23 matcher CPI fill updates `oiLong` (2 → 1) and `activeLegs` (3 → 2)
#guard
  let ms := tradeWithMatcherMetas tlDexKey tlPflLKey tlOwnLKey tlPflSKey
    tlMatcherProgKey tlMatcherCtxKey [tlMktKey]
  let ix := tradeWithMatcherSingleIx 1 1 1 200
  let (rc, c') := runEntryIxWithCpi tlMatcherChain ms [tlOwnLKey] ix tlMatcherStub
  match c'.accts tlMktKey with
  | some m => rc == 0 && (Market.readBytes m.data).oiLong == 1 && (Market.readBytes m.data).activeLegs == 2
  | none => false

-- Missing taker owner signature rejected with `Err.missingRequiredSignature`
#guard
  let ms := tradeWithMatcherMetas tlDexKey tlPflLKey tlOwnLKey tlPflSKey
    tlMatcherProgKey tlMatcherCtxKey [tlMktKey]
  let ix := tradeWithMatcherSingleIx 1 1 1 200
  (runEntryIxWithCpi tlMatcherChain ms [] ix tlMatcherStub).1 == Err.missingRequiredSignature

-- Unpinned `lpPfl.matcherCtx = 0` rejected with `PErr.invalidMatcher`
#guard
  let cBad := WitnessAuto.mkChain 1
    [tlDexAcct, tlTradeMktAcct,
     tlTradePflAcct tlPflLKey tlOwnLKey SIDE_LONG 2,
     tlTradePflAcct tlPflSKey tlOwnSKey SIDE_SHORT 1,
     tlMatcherProgAcct, tlMatcherCtxAcct]
  let ms := tradeWithMatcherMetas tlDexKey tlPflLKey tlOwnLKey tlPflSKey
    tlMatcherProgKey tlMatcherCtxKey [tlMktKey]
  let ix := tradeWithMatcherSingleIx 1 1 1 200
  (runEntryIxWithCpi cBad ms [tlOwnLKey] ix tlMatcherStub).1 == PErr.invalidMatcher

-- Aliased portfolios (`takerPfl = lpPfl`) rejected with `PErr.aliasedAccounts`
#guard
  let ms := tradeWithMatcherMetas tlDexKey tlPflLKey tlOwnLKey tlPflLKey
    tlMatcherProgKey tlMatcherCtxKey [tlMktKey]
  let ix := tradeWithMatcherSingleIx 1 1 1 200
  (runEntryIxWithCpi tlMatcherChain ms [tlOwnLKey] ix tlMatcherStub).1 == PErr.aliasedAccounts

end Percolator.Core.Abi
