import Percolator.Matchers.Impl.Common
import LeanSVM.Verify.CalleeLink

/-!
# Percolator.Matchers.Audit.Common

Unified Op 23 (`TradeWithMatcher`) callee contract shared across all three companion matcher
programs (`Percolator.Matcher`, `Percolator.LimitMatcher`, `Percolator.OracleAmmMatcher`):

1. `MatcherReturnOk`: Chain-level return header (`magic = MAGIC_MRET`, `status = 0`,
   `seq = preSeq + 1`), per-leg price/fill bounds (`0 < execP ≤ MAX_PRICE`, `fillQ ≤ maxQty`),
   and `{ctx}` account frame.
2. `MatcherCpiReturnOk`: Caller-memory CPI-level return contract for
   `calleeLinkedProgramCpiHandler calleeProgId prog fallback mem inv = (0, proposedMem)`,
   directly consumable by Core Op 23 (`handleTradeWithMatcher`).
3. `MatcherDispatchSpec`: Single-slot SVM dispatch specification consumed by the generic
   `cpi_of_dispatch` bridge theorem (`Percolator.Matchers.Proofs.cpi_of_dispatch`).

Zero transitive imports of `Percolator.Core.*` or `Percolator.Verify.*`.
-/
namespace Percolator.Matchers.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Matchers.Impl

/-! ### 1. Chain-Level Unified Op 23 Return Contract (`MatcherReturnOk`) -/

/-- Unified Op 23 (`TradeWithMatcher`) Chain-level callee contract satisfied by all three
    companion matchers:
    - `ctx` is updated with 16 B `MatcherReturnView` header `⟨MAGIC_MRET, 0, preSeq + 1⟩`,
    - for all `1 ≤ k ≤ 8` legs (`j < k`), `0 < execPrice_j ≤ MAX_PRICE` and
      `fillQty_j ≤ maxQty_j`,
    - every account outside `{ctxKey}` is preserved bit-for-bit. -/
def MatcherReturnOk (c c' : Chain) (ctxKey : Pubkey) (ix : ByteArray) (preSeq : UInt64) : Prop :=
  ∃ ctx',
    c'.accts ctxKey = some ctx' ∧
    let k := (byteArrayRead ix 1).toNat
    1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 32 + k * 48 ≤ ix.size ∧
    readMatcherReturn ctx'.data = ⟨MAGIC_MRET, 0, preSeq + 1⟩ ∧
    (∀ j, j < k →
      0 < readQuotePrice ctx'.data j ∧
      readQuotePrice ctx'.data j ≤ MAX_PRICE ∧
      readQuoteQty ctx'.data j ≤ byteArrayReadU64 ix (32 + j * 48 + 16)) ∧
    (∀ a, a ≠ ctxKey → c'.accts a = c.accts a)

/-! ### 2. CPI Caller-Memory Return Contract (`MatcherCpiReturnOk`) -/

/-- Unified Op 23 (`TradeWithMatcher`) CPI caller-memory postcondition directly consumable by
    Core Op 23 after invoking a companion matcher via `calleeLinkedProgramCpiHandler`:
    - `proposedMem` holds `⟨MAGIC_MRET, 0, preSeq + 1⟩` at `ctxInfo.dataPtr[0..16)`,
    - for every leg `j < k`, `0 < execPrice_j ≤ MAX_PRICE` and `fillQty_j ≤ maxQty_j`,
    - every caller memory byte outside `ctxInfo`'s account slots is unchanged. -/
def MatcherCpiReturnOk (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (ctxInfo : CpiAccountInfo) (preSeq : UInt64) : Prop :=
  let k := (mem (inv.dataPtr + 1)).toNat
  1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 32 + k * 48 ≤ inv.dataLen.toNat ∧
  memReadU32 proposedMem ctxInfo.dataPtr = MAGIC_MRET ∧
  memReadU32 proposedMem (ctxInfo.dataPtr + 4) = 0 ∧
  memReadU64 proposedMem (ctxInfo.dataPtr + 8) = preSeq + 1 ∧
  (∀ j, j < k →
    let px := memReadU64 proposedMem (ctxInfo.dataPtr + UInt64.ofNat (16 + j * 16))
    let fq := memReadU64 proposedMem (ctxInfo.dataPtr + UInt64.ofNat (16 + j * 16 + 8))
    let maxQ := memReadU64 mem (inv.dataPtr + UInt64.ofNat (32 + j * 48 + 16))
    0 < px ∧ px ≤ MAX_PRICE ∧ fq ≤ maxQ) ∧
  (∀ x : Ptr,
    ¬ inSpanNat ctxInfo.dataPtr ctxInfo.dataLen.toNat x →
    ¬ inSpanNat ctxInfo.ownerPtr 32 x →
    ¬ inSpanNat (ctxInfo.infoPtr + 16) 8 x →
    ¬ inSpanNat (ctxInfo.lamportsPtr + 8) 8 x →
    ¬ inSpan ctxInfo.lamportsPtr 8 x →
    proposedMem x = mem x)

/-- Caller-side CPI invocation preconditions matching Core Op 23 (`handleTradeWithMatcher`):
    - `inv` resolves to `ctxInfo :: rest` with `ctxInfo` non-dup, writable, callee-owned,
      and sole writable account in `inv` (no other account in `inv` is writable),
    - `ctxInfo.dataPtr` is disjoint from `ctxInfo.lamportsPtr[0..8)`,
    - `ctxInfo.dataPtr` and `inv.dataPtr` do not wrap `2^64`,
    - `inv` instruction buffer starts with Op 2 (`mem inv.dataPtr = 2`) and carries
      `reqSeq = preSeq + 1` at offset `24`. -/
def MatcherCpiCallPre (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (ctxInfo : CpiAccountInfo) (preSeq : UInt64) : Prop :=
  ∃ resolved,
    resolveCpiInfos mem inv = some resolved ∧
    resolved.head? = some ctxInfo ∧
    cpiMetaAllowsWrite mem inv ctxInfo = true ∧
    memEq32 mem ctxInfo.ownerPtr inv.progKeyPtr = true ∧
    (∀ info ∈ cpiInfoPool inv, info ≠ ctxInfo → cpiMetaAllowsWrite mem inv info = false) ∧
    (∀ j (hj : j < resolved.length), 0 < j →
      cpiMetaAllowsWrite mem inv (resolved[j]'hj) = false) ∧
    (∀ off, off < ctxInfo.dataLen.toNat →
      ¬ inSpan ctxInfo.lamportsPtr 8 (ctxInfo.dataPtr + UInt64.ofNat off)) ∧
    ctxInfo.dataPtr.toNat + ctxInfo.dataLen.toNat ≤ 2 ^ 64 ∧
    inv.dataPtr.toNat + inv.dataLen.toNat ≤ 2 ^ 64 ∧
    0 < inv.dataLen.toNat ∧
    mem inv.dataPtr = 2 ∧
    32 ≤ inv.dataLen.toNat ∧
    memReadU64 mem (inv.dataPtr + 24) = preSeq + 1

/-- Generic SVM-level Op 2 return specification on a marshaled `ValidSerializedInput` state:
    any matcher `dispatch` satisfying this spec is automatically lifted to `MatcherCpiReturnOk`
    on `calleeLinkedProgramCpiHandler` by `cpi_of_dispatch`. -/
def MatcherDispatchSvmSpec (prog : SvmProgram)
    (ExtraPre : (UInt64 → UInt8) → CpiInvocation → Prop) : Prop :=
  ∀ calleeProgId mem inv cs cs',
    isProgInv calleeProgId mem inv →
    ExtraPre mem inv →
    marshalCpiCalleeState calleeProgId mem inv = some cs →
    ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
    prog ACC_MEM_LO cs = .ok () cs' →
    let specs := cpiCalleeAccSpecs mem inv
    let d0 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    let ixPtr := afterAccsPtr ACC_MEM_LO specs + 8
    let k := (cs.readU8 (ixPtr + 1)).toNat
    1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 32 + k * 48 ≤ inv.dataLen.toNat ∧
    16 + k * 16 ≤ (specs[0]?.map (·.dataLen.toNat) |>.getD 0) ∧
    cs'.readU32 d0 = MAGIC_MRET ∧
    cs'.readU32 (d0 + 4) = 0 ∧
    cs'.readU64 (d0 + 8) = cs.readU64 (ixPtr + 24) ∧
    (∀ j, j < k →
      let px := cs'.readU64 (d0 + UInt64.ofNat (16 + j * 16))
      let fq := cs'.readU64 (d0 + UInt64.ofNat (16 + j * 16 + 8))
      let maxQ := cs.readU64 (ixPtr + UInt64.ofNat (32 + j * 48 + 16))
      0 < px ∧ px ≤ MAX_PRICE ∧ fq ≤ maxQ) ∧
    MemStackOr cs cs' (inSpanNat d0 (specs[0]?.map (·.dataLen.toNat) |>.getD 0))

/-- PropAMM Ask headroom premise: because `Percolator.Matcher` does not itself clamp Ask prices
    against `MAX_PRICE` (Core Op 23 rejects `execPrice > MAX_PRICE` independently), PropAMM's
    `execP ≤ MAX_PRICE` holds whenever buying legs have `markP + markP * maxMove / BPS_DEN ≤ MAX_PRICE`. -/
def PropAskHeadroom (ix : ByteArray) : Prop :=
  ∀ j, j < (byteArrayRead ix 1).toNat →
    let o := 32 + j * 48
    Matcher.offerIsBuying (byteArrayRead ix o) (byteArrayRead ix (o + 1)) = true →
    let markP := byteArrayReadU64 ix (o + 32)
    let maxMove := byteArrayReadU64 ix (o + 40)
    markP.toNat + markP.toNat * maxMove.toNat / BPS_DEN.toNat ≤ MAX_PRICE.toNat

/-- Caller-memory counterpart of `PropAskHeadroom` for PropAMM CPI invocations. -/
def PropCpiAskHeadroom (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ j, j < (mem (inv.dataPtr + 1)).toNat →
    let o := inv.dataPtr + UInt64.ofNat (32 + j * 48)
    Matcher.offerIsBuying (mem o) (mem (o + 1)) = true →
    let markP := memReadU64 mem (o + 32)
    let maxMove := memReadU64 mem (o + 40)
    markP.toNat + markP.toNat * maxMove.toNat / BPS_DEN.toNat ≤ MAX_PRICE.toNat

end Percolator.Matchers.Audit
