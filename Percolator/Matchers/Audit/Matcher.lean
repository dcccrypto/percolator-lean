import Percolator.Matchers.Audit.Common

/-!
# Percolator.Matchers.Audit.Matcher

Concise user-facing security promises directly over REAL compiled `Percolator.Matcher.dispatch`
(`PropAMM`, 0-signer multi-market CPI-out matcher, Ops 0, 1, 2 + unknown opcode rejection),
paired 1-to-1 with concrete outer-existential (`∃`) non-vacuity witnesses (`*NV`).

Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Matcher Percolator.Matchers.Impl

/-! ### Promise M1: `InitPropAmm` (Op 0) Authority, Allowlist Pinning & Frame -/

/-- Any passing Op 0 (`InitPropAmm`) enforces co-signing of both `ctx` and `owner`, writable
    program-owned uninitialized 272 B `ctx` (`magic == 0`), valid quoting bounds
    (`1 ≤ nAllowed ≤ 8`, `halfSpreadBps ≤ BPS_DEN`, `0 < maxFillQty`), writes `MAGIC_MRET`,
    pins `owner` and positive `allowedMarkets[0..nAllowed-1]`, and preserves every account
    outside `{ctx}` bit-for-bit. -/
def MatcherInitPinsAuthorityAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 →
    matcherOk c pid ms sg ix = true →
    ∃ ctx owner rest ctx',
      ms = ctx :: owner :: rest ∧
      let c0 := readPropCtx (c.acctOrEmpty ctx.key).data
      let nAllowed := (byteArrayRead ix 2).toNat
      let halfSp := byteArrayReadU64 ix 4
      let impact := byteArrayReadU64 ix 12
      let maxFill := byteArrayReadU64 ix 20
      ctx.key ≠ owner.key ∧ ctx.key ∈ sg ∧ owner.key ∈ sg ∧
      metaIsWritable ms ctx.key = true ∧ (c.acctOrEmpty ctx.key).owner = pid ∧
      (c.acctOrEmpty ctx.key).data.size = PropOff.size.toNat ∧
      c0.ret.magic = 0 ∧ 36 ≤ ix.size ∧ 1 ≤ nAllowed ∧ nAllowed ≤ MAX_LEGS.toNat ∧
      28 + nAllowed * 8 ≤ ix.size ∧ halfSp ≤ BPS_DEN ∧ 0 < maxFill ∧
      (runMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readPropCtx ctx'.data
      c'.ret.magic = MAGIC_MRET ∧ c'.ret.status = 0 ∧ c'.owner = owner.key ∧
      c'.halfSpreadBps = halfSp ∧ c'.impactBps = impact ∧ c'.maxFillQty = maxFill ∧
      c'.paused = byteArrayRead ix 1 ∧ c'.allowedCount = byteArrayRead ix 2 ∧
      (∀ i, i < nAllowed →
        readPropAllowed ctx'.data i = byteArrayReadU64 ix (28 + i * 8) ∧
        0 < readPropAllowed ctx'.data i) ∧
      (∀ k, k ≠ ctx.key → (runMatcher c pid ms sg ix).accts k = c.accts k)

/-! ### Promise M2: `UpdatePropAmm` (Op 1) Owner Auth, Immutable Allowlist & Frame -/

/-- Any passing Op 1 (`UpdatePropAmm`) enforces `owner` signature matching pinned `ctx.owner`,
    valid bounds (`halfSpreadBps ≤ BPS_DEN`, `0 < maxFillQty`), updates only quoting parameters,
    preserves `magic`, `owner`, `allowedCount`, and ALL 8 `allowedMarkets` immutably, and
    leaves every account outside `{ctx}` untouched. -/
def MatcherUpdateAuthAndImmutableAllowlist : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    matcherOk c pid ms sg ix = true →
    ∃ ctx owner rest ctx',
      ms = ctx :: owner :: rest ∧
      let c0 := readPropCtx (c.acctOrEmpty ctx.key).data
      ctx.key ≠ owner.key ∧ owner.key ∈ sg ∧ owner.key = c0.owner ∧
      metaIsWritable ms ctx.key = true ∧ (c.acctOrEmpty ctx.key).owner = pid ∧
      c0.ret.magic = MAGIC_MRET ∧ 28 ≤ ix.size ∧
      byteArrayReadU64 ix 4 ≤ BPS_DEN ∧ 0 < byteArrayReadU64 ix 20 ∧
      (runMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readPropCtx ctx'.data
      c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧
      c'.paused = byteArrayRead ix 1 ∧
      c'.halfSpreadBps = byteArrayReadU64 ix 4 ∧
      c'.impactBps = byteArrayReadU64 ix 12 ∧
      c'.maxFillQty = byteArrayReadU64 ix 20 ∧
      c'.allowedCount = c0.allowedCount ∧
      (∀ i, i < MAX_LEGS.toNat →
        readPropAllowed ctx'.data i = readPropAllowed (c.acctOrEmpty ctx.key).data i) ∧
      (∀ k, k ≠ ctx.key → (runMatcher c pid ms sg ix).accts k = c.accts k)

/-! ### Promise M3: `PropAmmQuote` (Op 2) Allowlist, Pricing/Fill Bounds, Return Format & Frame -/

/-- Per-leg security guarantee on a passing `PropAmmQuote` (Op 2) leg `j`: valid mode, fresh
    mark, allowlisted market, capped fill qty, LP-favorable Ask/Bid direction, and `maxMove`
    clamp bound. -/
def PropQuoteLegBound (ctx0Data ctx'Data ix : ByteArray) (j : Nat) : Prop :=
  let o := 32 + j * 48
  let mode := byteArrayRead ix o
  let side := byteArrayRead ix (o + 1)
  let rFlags := byteArrayRead ix (o + 2)
  let mid := byteArrayReadU64 ix (o + 8)
  let maxQty := byteArrayReadU64 ix (o + 16)
  let markP := byteArrayReadU64 ix (o + 32)
  let maxMove := byteArrayReadU64 ix (o + 40)
  let c0 := readPropCtx ctx0Data
  let execP := readQuotePrice ctx'Data j
  let fillQ := readQuoteQty ctx'Data j
  (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ (rFlags &&& 1) = 0 ∧
  0 < maxQty ∧ 0 < markP ∧ markP ≤ MAX_PRICE ∧ 0 < execP ∧
  (∃ a, a < c0.allowedCount.toNat ∧ readPropAllowed ctx0Data a = mid) ∧
  fillQ = cappedFill maxQty c0.maxFillQty ∧
  fillQ ≤ maxQty ∧ fillQ ≤ c0.maxFillQty ∧
  (if offerIsBuying mode side then
     markP.toNat ≤ execP.toNat ∧
     execP.toNat - markP.toNat ≤ markP.toNat * maxMove.toNat / BPS_DEN.toNat
   else
     execP.toNat ≤ markP.toNat ∧
     markP.toNat - execP.toNat ≤ markP.toNat * maxMove.toNat / BPS_DEN.toNat) ∧
  (offerIsBuying mode side = false ∨
   markP.toNat + markP.toNat * maxMove.toNat / BPS_DEN.toNat ≤ MAX_PRICE.toNat →
   execP ≤ MAX_PRICE)

/-- Any passing Op 2 (`PropAmmQuote`) verifies writable active unpaused `ctx`, writes exact
    `MatcherReturn` header `(MAGIC_MRET, 0, reqSeq)`, enforces `PropQuoteLegBound` on all
    `1 ≤ k ≤ 8` legs, preserves all config and allowlist fields, and leaves every account
    outside `{ctx}` untouched. -/
def MatcherQuoteBoundsReturnAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    matcherOk c pid ms sg ix = true →
    ∃ ctx rest ctx',
      ms = ctx :: rest ∧
      let c0 := readPropCtx (c.acctOrEmpty ctx.key).data
      let k := (byteArrayRead ix 1).toNat
      metaIsWritable ms ctx.key = true ∧ (c.acctOrEmpty ctx.key).owner = pid ∧
      c0.ret.magic = MAGIC_MRET ∧ c0.paused = 0 ∧
      1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 32 + k * 48 ≤ ix.size ∧
      1 ≤ c0.allowedCount.toNat ∧ c0.allowedCount.toNat ≤ MAX_LEGS.toNat ∧
      (runMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readPropCtx ctx'.data
      c'.ret = ⟨MAGIC_MRET, 0, byteArrayReadU64 ix 24⟩ ∧
      (∀ j, j < k → PropQuoteLegBound (c.acctOrEmpty ctx.key).data ctx'.data ix j) ∧
      c'.owner = c0.owner ∧ c'.halfSpreadBps = c0.halfSpreadBps ∧
      c'.impactBps = c0.impactBps ∧ c'.maxFillQty = c0.maxFillQty ∧
      c'.paused = c0.paused ∧ c'.allowedCount = c0.allowedCount ∧
      (∀ i, i < MAX_LEGS.toNat →
        readPropAllowed ctx'.data i = readPropAllowed (c.acctOrEmpty ctx.key).data i) ∧
      (∀ kAcc, kAcc ≠ ctx.key → (runMatcher c pid ms sg ix).accts kAcc = c.accts kAcc)

/-! ### Promise M4: Rejection on Missing Auth, Paused Quoting, or Unknown Opcode -/

/-- `Percolator.Matcher.dispatch` rejects without mutating any account when:
    - Op 0 lacks `ctx` or `owner` signature,
    - Op 1 lacks `owner` signature or mismatches `ctx.owner`,
    - Op 2 is called on a paused `ctx` (`paused ≠ 0`), or
    - an unknown opcode (`op ≥ 3`) is passed. -/
def MatcherRejectsBadAuthOrPausedOrUnknown : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → 0 < ix.size →
    ((byteArrayRead ix 0 = 0 ∧ ∀ ctx owner rest, ms = ctx :: owner :: rest →
        ctx.key ∉ sg ∨ owner.key ∉ sg) ∨
     (byteArrayRead ix 0 = 1 ∧ ∀ ctx owner rest, ms = ctx :: owner :: rest →
        owner.key ∉ sg ∨ owner.key ≠ (readPropCtx (c.acctOrEmpty ctx.key).data).owner) ∨
     (byteArrayRead ix 0 = 2 ∧ ∀ ctx rest, ms = ctx :: rest →
        (readPropCtx (c.acctOrEmpty ctx.key).data).paused ≠ 0) ∨
     3 ≤ (byteArrayRead ix 0).toNat) →
    matcherOk c pid ms sg ix = false ∧ (runMatcher c pid ms sg ix).accts = c.accts

/-! ### Paired 1-to-1 Non-Vacuity Witnesses (`*NV`) -/

def MatcherInitPinsAuthorityAndFrameNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧ matcherOk c pid ms sg ix = true

def MatcherUpdateAuthAndImmutableAllowlistNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧ matcherOk c pid ms sg ix = true

def MatcherQuoteBoundsReturnAndFrameNV : Prop :=
  ∃ c pid ms sg ix ctx rest preSeq,
    ms = ctx :: rest ∧
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ matcherOk c pid ms sg ix = true ∧
    MatcherReturnOk c (runMatcher c pid ms sg ix) ctx.key ix preSeq ∧
    0 < readQuoteQty ((runMatcher c pid ms sg ix).acctOrEmpty ctx.key).data 0

def MatcherRejectsBadAuthOrPausedOrUnknownNV : Prop :=
  ∃ c pid ctx owner rest sg ixBad ixGood,
    let ms := ctx :: owner :: rest
    AgaveTxBounds c ms sg ixGood ∧ AgaveTxBounds c ms [] ixBad ∧
    0 < ixGood.size ∧ byteArrayRead ixGood 0 = 1 ∧
    0 < ixBad.size ∧ byteArrayRead ixBad 0 = 1 ∧
    matcherOk c pid ms sg ixGood = true ∧
    matcherOk c pid ms [] ixBad = false ∧
    (runMatcher c pid ms [] ixBad).accts = c.accts

/-- Master bundle for `Percolator.Matcher` (4 universal promises + 4 paired `*NV` witnesses). -/
def MatcherPromises : Prop :=
  MatcherInitPinsAuthorityAndFrame ∧ MatcherInitPinsAuthorityAndFrameNV ∧
  MatcherUpdateAuthAndImmutableAllowlist ∧ MatcherUpdateAuthAndImmutableAllowlistNV ∧
  MatcherQuoteBoundsReturnAndFrame ∧ MatcherQuoteBoundsReturnAndFrameNV ∧
  MatcherRejectsBadAuthOrPausedOrUnknown ∧ MatcherRejectsBadAuthOrPausedOrUnknownNV

end Percolator.Matchers.Audit
