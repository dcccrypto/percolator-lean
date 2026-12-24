import LeanSVM.Svm.Decl
import LeanSVM.Svm.DeclStage
import LeanSVM.Verify.DslSubWordAndSize
import Percolator.Layout

/-!
# Percolator.Matchers.Impl.MatcherDsl

Declarative `LeanSVM.Svm` DSL parts of the `Percolator.Matcher` PropAMM: every item below is
compiled into the handler that `Matcher.dispatch` runs.

* Op 0 (`InitPropAmm`): `initQ`, the `Query` guard and argument phase.
* Op 1 (`UpdatePropAmm`): `updateHandler`, the whole operation as a silent `VerifiedHandlerEv`.
* Op 2 (`PropAmmQuote`): `quoteGuardQ`, the `Query` guard and argument phase, and `quoteCommit`,
  the `VerifiedPostStage` that writes the `MatcherReturn` header after the quote loops.

Account loading, duplicate checks, the Op 0 context initialisation and the loops stay in
`Percolator.Matcher`. The context layout and error codes live here, under `Percolator.Matcher`.
-/
namespace Percolator.Matcher

open LeanSVM
open Percolator

namespace MErr
  def paused           : UInt64 := 200
  def marketNotAllowed : UInt64 := 201
end MErr

/-! Zero-copy Multi-Market CPI-Out PropAMM Context (`272` bytes):
    Bytes `0..144` hold the standard `percolator` `MatcherReturn` header
    (`16 B`: `[magic="MRET", status, seq]`) followed by up to `MAX_LEGS = 8` × `16 B`
    `(execPrice_i, fillQty_i)` quote slots (`16..144`).
    Bytes `144..208` hold mutable quoting params
    (`owner`, `halfSpreadBps`, `impactBps`, `maxFillQty`, `paused`).
    Bytes `201` + `208..272` hold the IMMUTABLE market allowlist
    (`allowedCount:u8`, `allowedMarkets:[u64, 8]`), so no anonymous attacker (nor PercolatorVault
    strategist) can ever force this LP onto a permissionless scam market. -/
namespace PropOff
  def size           : UInt64 := 272
  def magic          : UInt64 := 0   -- u32 ("MRET")
  def status         : UInt64 := 4   -- u32 (0 = ok)
  def seq            : UInt64 := 8   -- u64
  def quotesBase     : UInt64 := 16  -- 8 × 16B `(execPrice:u64, fillQty:u64)`
  def owner          : UInt64 := 144 -- Pubkey (32)
  def halfSpreadBps  : UInt64 := 176 -- u64
  def impactBps      : UInt64 := 184 -- u64
  def maxFillQty     : UInt64 := 192 -- u64
  def paused         : UInt64 := 200 -- u8
  def allowedCount   : UInt64 := 201 -- u8 (1..8, IMMUTABLE after InitPropAmm!)
  def allowedMarkets : UInt64 := 208 -- 8 × u64 (IMMUTABLE pinned marketId allowlist!)
end PropOff

namespace Dsl

open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslPostStage LeanSVM.Verify.DslSubWordAndSize

/-! ### 1. Op 0 (`InitPropAmm`), accounts `0: ctx (W, S)`, `1: owner (S)` -/

/-- Decoded Op 0 arguments. -/
structure InitArgs where
  paused        : UInt8
  nAllowed8     : UInt8
  halfSpreadBps : UInt64
  impactBps     : UInt64
  maxFillQty    : UInt64

/-- Signers, a writable program-owned blank context of the exact size, then the arguments. -/
@[inline] def initQ : Query (Fin 2) 36 InitArgs := do
  Query.check (← Query.signer 0) Err.missingRequiredSignature
  Query.check (← Query.signer 1) Err.missingRequiredSignature
  Query.check (← Query.writable 0) Err.invalidAccountData
  Query.check (← Query.same (.owner 0) .program) Err.illegalOwner
  Query.check ((← Query.lamports 0) != 0) Err.accountNotRentExempt
  Query.check ((← Query.size 0) == PropOff.size) Err.invalidAccountData
  Query.check ((← Query.tag 0 0) == 0) Err.accountAlreadyInitialized
  let paused ← Query.argByteAt 1
  let nAllowed8 ← Query.argByteAt 2
  let nAllowed := nAllowed8.toUInt64
  let halfSpreadBps ← Query.arg 4
  let impactBps ← Query.arg 12
  let maxFillQty ← Query.arg 20
  Query.check (nAllowed >= 1 && nAllowed <= MAX_LEGS && (← Query.ixLen) >= 28 + nAllowed * 8)
    PErr.invalidParams
  Query.check (halfSpreadBps <= BPS_DEN && maxFillQty > 0) PErr.invalidParams
  return ⟨paused, nAllowed8, halfSpreadBps, impactBps, maxFillQty⟩

/-! ### 2. Op 1 (`UpdatePropAmm`), accounts `0: ctx (W)`, `1: owner (S)` -/

/-- Decoded Op 1 arguments and the context word holding `paused` and `allowedCount`. -/
structure UpdateRead where
  paused     : UInt8
  halfSpread : UInt64
  impact     : UInt64
  maxFill    : UInt64
  word200    : UInt64

/-- Op 1 as one declarative operation: the owner rewrites the quoting parameters.
    `paused` is one byte of the word at `PropOff.paused`, and the other seven bytes are written back
    unchanged. -/
@[inline] def updateHandler : VerifiedHandlerEv (Fin 2) 28 UpdateRead UInt64 where
  target := 0
  specs  := []
  read   := do
    Query.check (← Query.signer 1) Err.missingRequiredSignature
    Query.check (← Query.writable 0) Err.invalidAccountData
    Query.check (← Query.same (.owner 0) .program) Err.illegalOwner
    Query.check ((← Query.size 0) == PropOff.size) Err.invalidAccountData
    Query.check ((← Query.tag 0 PropOff.magic) == MAGIC_MRET) PErr.invalidMagic
    Query.check (← Query.same (.account 1) (.field 0 PropOff.owner)) PErr.ownerMismatch
    let paused ← Query.argByteAt 1
    let halfSpread ← Query.arg 4
    let impact ← Query.arg 12
    let maxFill ← Query.arg 20
    Query.check (halfSpread <= BPS_DEN && maxFill > 0) PErr.invalidParams
    let word200 ← Query.word 0 PropOff.paused
    return ⟨paused, halfSpread, impact, maxFill, word200⟩
  compute := fun r _ => Pure.pure r.word200
  -- `put` prepends a store: the stores run as `paused`, `halfSpreadBps`, `impactBps`, `maxFillQty`.
  fields  := fun r _ w => putU8 PropOff.paused 0 w r.paused
    (Writes.nil.put PropOff.maxFillQty r.maxFill
      |>.put PropOff.impactBps r.impact
      |>.put PropOff.halfSpreadBps r.halfSpread)
  event   := fun _ _ _ => DeclEvent.silent

/-! ### 3. Op 2 (`PropAmmQuote`), accounts `0: ctx (W)`, no signers -/

/-- Decoded Op 2 arguments and context parameters. -/
structure QuoteArgs where
  k        : UInt64
  nAllowed : UInt64
  reqSeq   : UInt64
  halfSp   : UInt64
  maxFill  : UInt64

/-- A writable, program-owned, initialised and unpaused context, then the batch header. -/
@[inline] def quoteGuardQ : Query (Fin 1) 80 QuoteArgs := do
  Query.check (← Query.writable 0) Err.invalidAccountData
  Query.check (← Query.same (.owner 0) .program) Err.illegalOwner
  Query.check ((← Query.size 0) == PropOff.size) Err.invalidAccountData
  Query.check ((← Query.tag 0 PropOff.magic) == MAGIC_MRET) PErr.invalidMagic
  Query.check ((← Query.byte 0 PropOff.paused) == 0) MErr.paused
  let k := (← Query.argByteAt 1).toUInt64
  Query.check (k >= 1 && k <= MAX_LEGS && (← Query.ixLen) >= 32 + k * 48) Err.invalidInstructionData
  let nAllowed := (← Query.byte 0 PropOff.allowedCount).toUInt64
  Query.check (nAllowed >= 1 && nAllowed <= MAX_LEGS) MErr.marketNotAllowed
  let reqSeq ← Query.arg 24
  let halfSp ← Query.word 0 PropOff.halfSpreadBps
  Query.check (halfSp <= BPS_DEN) PErr.invalidParams
  let maxFill ← Query.word 0 PropOff.maxFillQty
  return ⟨k, nAllowed, reqSeq, halfSp, maxFill⟩

/-- Op 2 final stage. `prefixStage` performs the guards and the quote loops and returns the request
    sequence number. The stage then writes `[magic = "MRET", status = 0]` as one word, and `seq`. -/
@[inline] def quoteCommit (prefixStage : Query.Cursor (Fin 1) → SolanaM UInt64) :
    VerifiedPostStage (Fin 1) 0 UInt64 Unit Unit :=
  VerifiedPostStageN.mk1 (prefixStage := prefixStage) (target := 0)
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun reqSeq _ _ _ =>
      LeanSVM.Writes.nil.put PropOff.seq reqSeq
        |>.put PropOff.magic MAGIC_MRET.toUInt64)

end Dsl
end Percolator.Matcher
