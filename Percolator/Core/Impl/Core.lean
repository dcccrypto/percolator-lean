import Percolator.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Core.Impl.Core

Declarative `LeanSVM.Verify.DslEvent.VerifiedHandlerEv` (`DeclEvent.silent`, 0 log CU)
specifications for REAL compiled `Percolator.Core.dispatch` handlers (zero hardcoded offsets
or magic numbers — every layout constant comes straight from `Percolator.Layout`):
- `startWindDownHandler` (Op 14 `IxOp.startWindDown`)
- `clearMatcherHandler` (Op 22 `IxOp.setPortfolioMatcher`, 2 accounts: clear binding)
- `bindMatcherHandler` (Op 22 `IxOp.setPortfolioMatcher`, 3 accounts: bind `matcherCtx`)
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent
open Percolator

/-- Read the 32-byte account pubkey of slot `i` as a `Query` (backed by `Decodes.key`). -/
@[inline] def readKey {ι : Type} {l : Nat} (i : ι) : Query ι l Pubkey :=
  ⟨fun p => loadPubkeyAt (AccountView.keyPtr (p.slot i)) 0,
   fun x => .ok (x.key i),
   fun _ => True,
   fun h _ => by
     have hk := h.key (.account i) trivial
     exact (loadPubkeyAt_ok_iff _ 0 _ _ _).mpr ⟨by simpa [Key.ptr, Key.get, u64_add_0] using hk.symm, rfl⟩⟩

/-- Shared `AccountSpec` for a writable program-owned `Market` account. -/
@[inline] def marketSpec {ι : Type} : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := Market.size
    tag      := some (Market.magicOff, MAGIC_MARKET)
    errTag   := PErr.invalidMagic }

/-- Shared `AccountSpec` for a writable program-owned `Portfolio` account. -/
@[inline] def portfolioSpec {ι : Type} : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := PflOff.size
    tag      := some (PortfolioHeader.magicOff, MAGIC_PORTFOLIO)
    errTag   := PErr.invalidMagic }

/-- Shared `AccountSpec` for a required transaction signer. -/
@[inline] def signerSpec {ι : Type} : AccountSpec ι :=
  { signer := true }

/-- Op 14 (`IxOp.startWindDown`): permissionlessly transition an active market with a
    stale oracle into `STATUS_WINDDOWN`, modifying only the status byte inside word 0. -/
@[inline] def startWindDownHandler : VerifiedHandlerEv (Fin 1) 1 (UInt64 × UInt64 × UInt64) UInt64 where
  target := 0
  specs  := [(0, marketSpec)]
  read   := do
    let sz ← Query.size 0
    Query.check (sz == Market.size) Err.invalidAccountData
    let st ← Query.byte 0 Market.statusOff
    Query.check (st == STATUS_ACTIVE) PErr.invalidStatus
    let w0 ← Query.word 0 Market.magicOff
    let last ← Query.word 0 Market.lastOracleSlotOff
    let limit ← Query.word 0 Market.maxStalenessOff
    return (w0, last, limit)
  compute := fun (w0, last, limit) slot => do
    let age := if slot >= last then slot - last else 0
    Scalar.require (age > limit) PErr.oracleNotStale
    let shift : UInt64 := Market.statusOff * 8
    let mask : UInt64 := ~~~((0xFF : UInt64) <<< shift)
    return (w0 &&& mask) ||| (STATUS_WINDDOWN.toUInt64 <<< shift)
  fields := fun _ _ w0' =>
    LeanSVM.Writes.nil.put Market.magicOff w0'

/-- Op 22 (`IxOp.setPortfolioMatcher`, 2 accounts `[pfl, owner]`): owner clears
    `PortfolioHeader.matcherCtx` to `Pubkey.zero`. -/
@[inline] def clearMatcherHandler : VerifiedHandlerEv (Fin 2) 1 Unit Unit where
  target := 0
  specs  := [(0, portfolioSpec), (1, signerSpec)]
  read   := do
    let sz ← Query.size 0
    Query.check (sz == PflOff.size) Err.invalidAccountData
    let ok ← Query.same (.field 0 PortfolioHeader.ownerOff) (.account 1)
    Query.check ok PErr.ownerMismatch
  compute := fun _ _ => Pure.pure ()
  fields  := fun _ _ _ =>
    LeanSVM.Writes.nil
      |>.put (PortfolioHeader.matcherCtxOff + 24) 0
      |>.put (PortfolioHeader.matcherCtxOff + 16) 0
      |>.put (PortfolioHeader.matcherCtxOff + 8) 0
      |>.put PortfolioHeader.matcherCtxOff 0

/-- Op 22 (`IxOp.setPortfolioMatcher`, 3 accounts `[pfl, owner, matcherCtx]`): owner
    binds `PortfolioHeader.matcherCtx` to the 3rd account's pubkey. -/
@[inline] def bindMatcherHandler : VerifiedHandlerEv (Fin 3) 1 Pubkey Pubkey where
  target := 0
  specs  := [(0, portfolioSpec), (1, signerSpec)]
  read   := do
    let sz ← Query.size 0
    Query.check (sz == PflOff.size) Err.invalidAccountData
    let ok ← Query.same (.field 0 PortfolioHeader.ownerOff) (.account 1)
    Query.check ok PErr.ownerMismatch
    readKey 2
  compute := fun k _ => Pure.pure k
  fields  := fun _ _ k =>
    LeanSVM.Writes.nil
      |>.put (PortfolioHeader.matcherCtxOff + 24) k.w3
      |>.put (PortfolioHeader.matcherCtxOff + 16) k.w2
      |>.put (PortfolioHeader.matcherCtxOff + 8) k.w1
      |>.put PortfolioHeader.matcherCtxOff k.w0

/-- Canonical account list for Op 14 (`IxOp.startWindDown`, permissionless). -/
def windDownMetas (mktKey : Pubkey) : List TxAccMeta :=
  [⟨mktKey, true⟩]

/-- Canonical account list for Op 22 (`IxOp.setPortfolioMatcher`, bind mode). -/
def bindMatcherMetas (pflKey ownerKey matcherKey : Pubkey) : List TxAccMeta :=
  [⟨pflKey, true⟩, ⟨ownerKey, false⟩, ⟨matcherKey, false⟩]

end Percolator.Core.Impl
