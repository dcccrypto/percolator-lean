import Percolator.Matchers.Audit.Common

/-!
# Percolator.Matchers.Audit.OracleAmmMatcher

Concise user-facing security promises directly over REAL compiled
`Percolator.OracleAmmMatcher.dispatch` (zero-owner multi-market EV+ GLFT / Avellaneda-Stoikov
Oracle AMM matcher, Ops 0, 2, 3, 4 + unknown/retired opcode rejection), paired 1-to-1 with
concrete outer-existential (`∃`) non-vacuity witnesses (`*NV`).

The one exception is `OracleAmmAdapterRejectsEwma`: a helper-level statement, without an `*NV`
witness and outside the `OracleAmmPromises` bundle.

Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.OracleAmmMatcher Percolator.Matchers.Impl

/-! ### Promise A1: `InitOracleAmm` (Op 0) Signer, EV+ Guard, Pinning & Frame -/

/-- Any passing Op 0 (`InitOracleAmm`) enforces `ctx` co-signing, writable program-owned
    uninitialized 1856 B `ctx`, non-zero pinned `lpPfl`, executable external `percProg ≠ pid`,
    `1 ≤ nMkts ≤ 8`, non-negative round-trip EV+ spread/skew invariant
    (`maxSkewBps + crossBetaBps ≤ baseSpreadBps + reduceSpreadBps ∧ crossBetaBps ≤ baseSpreadBps`),
    bounded leverage (`1 ≤ maxUtilBps ≤ 20_000`) and cooldown (`≤ MAX_AMM_COOLDOWN`), writes
    `MAGIC_MRET`, pins `(lpPfl, percolatorProg, allowedCount, startSlot = c.slot, exit = 0)`,
    and preserves every account outside `{ctx}` bit-for-bit.
    The adapter guard of `InitOracleAmm` is stated separately (`OracleAmmAdapterRejectsEwma`). -/
def OracleAmmInitPinsPortfolioMarketsAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 →
    oracleAmmOk c pid ms sg ix = true →
    ∃ ctx lpPfl percProg rest ctx',
      ms = ctx :: lpPfl :: percProg :: rest ∧
      let c0 := readAmmCtx (c.acctOrEmpty ctx.key).data
      let nMkts := (byteArrayRead ix 2).toNat
      let baseSp := byteArrayReadU64 ix 4
      let redSp := byteArrayReadU64 ix 12
      let maxSkew := byteArrayReadU64 ix 20
      let maxUtil := byteArrayReadU64 ix 44
      let crossB := (byteArrayReadU16 ix 52).toUInt64
      ctx.key ∈ sg ∧ metaIsWritable ms ctx.key = true ∧
      (c.acctOrEmpty ctx.key).owner = pid ∧
      (c.acctOrEmpty ctx.key).data.size = AmmOff.size.toNat ∧ c0.ret.magic = 0 ∧
      lpPfl.key ≠ Pubkey.zero ∧
      (c.acctOrEmpty percProg.key).executable = true ∧ percProg.key ≠ pid ∧
      1 ≤ nMkts ∧ nMkts ≤ MAX_LEGS.toNat ∧ 64 + nMkts * 80 ≤ ix.size ∧
      1 ≤ baseSp ∧ redSp ≤ baseSp ∧ baseSp ≤ BPS_DEN ∧ crossB ≤ baseSp ∧
      maxSkew ≤ BPS_DEN ∧ maxSkew.toNat + crossB.toNat ≤ baseSp.toNat + redSp.toNat ∧
      1 ≤ maxUtil ∧ maxUtil ≤ 20_000 ∧
      (runOracleAmm c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readAmmCtx ctx'.data
      c'.ret.magic = MAGIC_MRET ∧ c'.ret.status = 0 ∧
      c'.lpPfl = lpPfl.key ∧ c'.percolatorProg = percProg.key ∧
      c'.allowedCount = byteArrayRead ix 2 ∧
      c'.baseSpreadBps = baseSp ∧ c'.reduceSpreadBps = redSp ∧ c'.maxSkewBps = maxSkew ∧
      c'.cooldownSlots ≤ MAX_AMM_COOLDOWN ∧
      c'.startSlot = c.slot ∧ c'.exitRequestSlot = 0 ∧ c'.exitUnlockSlot = 0 ∧
      (∀ k, k ≠ ctx.key → (runOracleAmm c pid ms sg ix).accts k = c.accts k)

/-- `verifyOracleAdapterPda`, the helper through which `InitOracleAmm` binds each `OracleAdapter`,
    succeeds only if the adapter has `ewmaAlphaBps = 0` and the hybrid flag is not set: an EWMA
    adapter (`ewmaAlphaBps != 0`, #372) or a hybrid after-hours adapter (`FLAG_HYBRID_AH`, #375) is
    rejected, because its mark can differ from the raw feed. This is a statement about the helper.
    The `InitOracleAmm` call path is exercised by the ABI `#guard`s. -/
def OracleAmmAdapterRejectsEwma : Prop :=
  ∀ (adp : LeanSVM.AccountView) (mData : LeanSVM.Ptr) (s t : LeanSVM.SvmState),
    verifyOracleAdapterPda adp mData s = .ok () t →
    s.readU64 (LeanSVM.AccountView.dataPtr adp + Percolator.OracleAdapter.AdpOff.ewmaAlphaBps) = 0 ∧
      s.readU8 (LeanSVM.AccountView.dataPtr adp + Percolator.OracleAdapter.AdpOff.flags) &&&
        Percolator.OracleAdapter.FLAG_HYBRID_AH = 0

/-! ### Promise A2: `OracleAmmQuote` (Op 2) Pinning, Allowlist, Risk, Pricing, Return & Frame -/

/-- Full EV+ GLFT quote risk & pricing content for `OracleAmmMatcher` Op 2 (`OracleAmmQuote`):
    live-leg freshness (Issue #56 #2), pinned oracle feed freshness (`FeedFreshOk`) + confidence
    bound, exact `fillQ = min(maxQty, maxFill)` (capped at `ammInv` when reducing), `mode ≠ 1`
    mark band (`markLo ≤ execP ≤ markHi`), reducing vs increasing gating (`paused = 0`, exit
    cooldown open, `maxInv`, split `maxUtil`, Issue #59 10% IM entry cap), and LP-favorable
    execution side vs `max/min(markP, feedP) ± confPad`. -/
def OracleAmmQuoteContent (c : Chain) (ctxData feedData lpData : ByteArray) (mSlot : Nat)
    (mode takerIsLong isRamping : UInt8) (mid maxQty markP maxMove execP fillQ : UInt64) : Prop :=
  let c0 := readAmmCtx ctxData
  let s0 := readAmmSlot ctxData mSlot
  let p0 := PortfolioHeader.readBytes lpData
  let ammSlot := findPflLegIdx lpData mid
  let leg := readPflLeg lpData ammSlot
  let ammSide := if ammSlot < MAX_LEGS.toNat then leg.side else SIDE_FLAT
  let ammInv := if ammSlot < MAX_LEGS.toNat then leg.rawBasis else 0
  let isBuying := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  let isReducing :=
    (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
    (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
  let rawFill := if maxQty < s0.maxFillQty then maxQty else s0.maxFillQty
  let maxMoveDelta := markP.toNat * maxMove.toNat / BPS_DEN.toNat
  let markLo := if markP.toNat > maxMoveDelta then markP.toNat - maxMoveDelta else 1
  let markHi := markP.toNat + maxMoveDelta
  let equity := p0.capital.toNat + p0.totalLockedMm.toNat
  (ammSlot < MAX_LEGS.toNat → ammSide ≠ SIDE_FLAT →
    leg.bankruptMark = 0 ∧ leg.lastRefreshSlot = c.slot ∧
    ((isRamping &&& 4) = 0 ∨ leg.postOracle = 1)) ∧
  ∃ feedP feedC : UInt64,
    decodeFeedQuote feedData s0.feedType = some (feedP, feedC) ∧
    FeedFreshOk feedData s0.feedType ((s0.flags &&& 1) != 0) s0.feedId s0.maxFeedAge
      c.slot c.unixTimestamp ∧
    0 < feedP ∧ feedP ≤ MAX_PRICE ∧
    feedC.toNat ≤ feedP.toNat * s0.maxConfBps.toNat / BPS_DEN.toNat ∧
    let confPad :=
      if 0 < feedC.toNat ∧ 0 < c0.confMultBps.toNat then
        (feedC.toNat * c0.confMultBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
      else 0
    let refHi := max markP.toNat feedP.toNat
    let refLo := min markP.toNat feedP.toNat
    fillQ = (if isReducing && rawFill > ammInv then ammInv else rawFill) ∧
    (mode ≠ 1 → markLo ≤ execP.toNat ∧ execP.toNat ≤ markHi) ∧
    if isReducing = true then
      (mode = 1 ∨ mode = 4) ∧ (mode = 1 ∨ (isRamping &&& 3) = 0) ∧
      0 < fillQ ∧ fillQ.toNat = min rawFill.toNat ammInv.toNat ∧ fillQ ≤ ammInv
    else
      (c0.exitRequestSlot ≠ 0 → c.slot < c0.exitUnlockSlot) ∧
      c0.paused = 0 ∧ fillQ = rawFill ∧
      ammInv.toNat + fillQ.toNat ≤ s0.maxInvQty.toNat ∧
      (0 < c0.maxUtilBps →
        ((ammInv.toNat + fillQ.toNat) * refHi + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
          (equity * c0.maxUtilBps.toNat / BPS_DEN.toNat) / c0.allowedCount.toNat) ∧
      (let fillNot := (fillQ.toNat * refHi + POS_SCALE.toNat - 1) / POS_SCALE.toNat
       let linIm := (fillNot * s0.imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
       p0.totalIm.toNat + max linIm s0.minMm.toNat ≤ equity / 10) ∧
      if isBuying = true then
        refHi + confPad ≤ execP.toNat
      else
        confPad < refLo ∧ execP.toNat ≤ refLo - confPad

/-- Any passing Op 2 (`OracleAmmQuote`) enforces single-leg `k = 1`, valid mode (`0/1/4`),
    allowlisted market `mSlot < allowedCount`, pinned `lpPfl` and oracle feed, full EV+ risk
    and pricing content (`OracleAmmQuoteContent`), valid `MatcherReturn` header `(MAGIC_MRET,
    0, reqSeq)`, bounded execution price (`0 < execPrice ≤ MAX_PRICE`) and fill, preserves all
    immutable AMM config/allowlist fields, and leaves every account outside `{ctx}` untouched. -/
def OracleAmmQuoteAuthRiskReturnAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    oracleAmmOk c pid ms sg ix = true →
    ∃ ctx feedAcc lpPfl rest ctx' mSlot,
      ms = ctx :: feedAcc :: lpPfl :: rest ∧
      let c0 := readAmmCtx (c.acctOrEmpty ctx.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data
      let mode := byteArrayRead ix 32
      let takerIsLong := byteArrayRead ix 33
      let isRamping := byteArrayRead ix 34
      let mid := byteArrayReadU64 ix 40
      let maxQty := byteArrayReadU64 ix 48
      let markP := byteArrayReadU64 ix 64
      let maxMove := byteArrayReadU64 ix 72
      metaIsWritable ms ctx.key = true ∧ (c.acctOrEmpty ctx.key).owner = pid ∧
      c0.ret.magic = MAGIC_MRET ∧ 80 ≤ ix.size ∧ byteArrayRead ix 1 = 1 ∧
      (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty ∧ 0 < markP ∧
      1 ≤ c0.allowedCount.toNat ∧ c0.allowedCount.toNat ≤ MAX_LEGS.toNat ∧
      mSlot < c0.allowedCount.toNat ∧ readAmmAllowed (c.acctOrEmpty ctx.key).data mSlot = mid ∧
      lpPfl.key = c0.lpPfl ∧ (c.acctOrEmpty lpPfl.key).owner = c0.percolatorProg ∧
      (c.acctOrEmpty lpPfl.key).data.size = PflOff.size.toNat ∧
      p0.magic = MAGIC_PORTFOLIO ∧ p0.dex = c0.dex ∧ p0.matcherCtx = ctx.key ∧
      feedAcc.key = readAmmSlotFeedAccount (c.acctOrEmpty ctx.key).data mSlot ∧
      (c.acctOrEmpty feedAcc.key).owner = readAmmSlotFeedOwner (c.acctOrEmpty ctx.key).data mSlot ∧
      (runOracleAmm c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readAmmCtx ctx'.data
      let execP := readQuotePrice ctx'.data 0
      let fillQ := readQuoteQty ctx'.data 0
      c'.ret = ⟨MAGIC_MRET, 0, byteArrayReadU64 ix 24⟩ ∧
      0 < execP ∧ execP ≤ MAX_PRICE ∧
      fillQ ≤ maxQty ∧ fillQ ≤ readAmmSlotMaxFill (c.acctOrEmpty ctx.key).data mSlot ∧
      OracleAmmQuoteContent c (c.acctOrEmpty ctx.key).data (c.acctOrEmpty feedAcc.key).data
        (c.acctOrEmpty lpPfl.key).data mSlot mode takerIsLong isRamping
        mid maxQty markP maxMove execP fillQ ∧
      c'.lpPfl = c0.lpPfl ∧ c'.dex = c0.dex ∧ c'.percolatorProg = c0.percolatorProg ∧
      c'.baseSpreadBps = c0.baseSpreadBps ∧ c'.reduceSpreadBps = c0.reduceSpreadBps ∧
      c'.maxSkewBps = c0.maxSkewBps ∧ c'.paused = c0.paused ∧
      c'.allowedCount = c0.allowedCount ∧ c'.cooldownSlots = c0.cooldownSlots ∧
      (∀ i, i < MAX_LEGS.toNat →
        readAmmAllowed ctx'.data i = readAmmAllowed (c.acctOrEmpty ctx.key).data i) ∧
      (∀ k, k ≠ ctx.key → (runOracleAmm c pid ms sg ix).accts k = c.accts k)

/-! ### Promise A3: `RequestAmmExit` & `CancelAmmExit` (Ops 3 & 4) Auth, Cooldown & Frame -/

/-- Any passing Op 3 (`RequestAmmExit`) or Op 4 (`CancelAmmExit`) enforces `lpOwner` signature
    matching pinned `lpPfl.owner`, pinned `lpPfl` (`lpPfl.key = ctx.lpPfl`, owned by
    `ctx.percolatorProg`, `MAGIC_PORTFOLIO`):
    - Op 3 enforces `paused = 0`, `exitRequestSlot = 0`, non-wrapping `c.slot + cooldownSlots`,
      sets `exitRequestSlot := c.slot`, `exitUnlockSlot := c.slot + cooldownSlots`,
      `lastRewardSlot := c.slot`, and monotonically updates `cumActiveSlots`.
    - Op 4 enforces `exitRequestSlot ≠ 0`, zeroes `exitRequestSlot` and `exitUnlockSlot`, and
      resets `startSlot := c.slot`, `lastRewardSlot := c.slot`.
    Both preserve all immutable AMM config/allowlist fields and every account outside `{ctx}`. -/
def OracleAmmExitControlAuthCooldownAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → (byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4) →
    oracleAmmOk c pid ms sg ix = true →
    ∃ ctx lpPfl lpOwner rest ctx',
      ms = ctx :: lpPfl :: lpOwner :: rest ∧
      let c0 := readAmmCtx (c.acctOrEmpty ctx.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data
      metaIsWritable ms ctx.key = true ∧ (c.acctOrEmpty ctx.key).owner = pid ∧
      c0.ret.magic = MAGIC_MRET ∧
      lpPfl.key = c0.lpPfl ∧ (c.acctOrEmpty lpPfl.key).owner = c0.percolatorProg ∧
      (c.acctOrEmpty lpPfl.key).data.size = PflOff.size.toNat ∧
      p0.magic = MAGIC_PORTFOLIO ∧ lpOwner.key ∈ sg ∧ lpOwner.key = p0.owner ∧
      (runOracleAmm c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readAmmCtx ctx'.data
      c'.ret.magic = MAGIC_MRET ∧ c'.lpPfl = c0.lpPfl ∧ c'.dex = c0.dex ∧
      c'.percolatorProg = c0.percolatorProg ∧ c'.allowedCount = c0.allowedCount ∧
      c'.cooldownSlots = c0.cooldownSlots ∧ c'.paused = c0.paused ∧
      (byteArrayRead ix 0 = 3 →
        c0.paused = 0 ∧ c0.exitRequestSlot = 0 ∧
        c.slot.toNat + c0.cooldownSlots.toNat < 2 ^ 64 ∧
        c'.exitRequestSlot = c.slot ∧
        c'.exitUnlockSlot = c.slot + c0.cooldownSlots ∧
        c'.lastRewardSlot = c.slot ∧
        c0.cumActiveSlots ≤ c'.cumActiveSlots) ∧
      (byteArrayRead ix 0 = 4 →
        c0.exitRequestSlot ≠ 0 ∧
        c'.exitRequestSlot = 0 ∧ c'.exitUnlockSlot = 0 ∧
        c'.startSlot = c.slot ∧ c'.lastRewardSlot = c.slot) ∧
      (∀ i, i < MAX_LEGS.toNat →
        readAmmAllowed ctx'.data i = readAmmAllowed (c.acctOrEmpty ctx.key).data i) ∧
      (∀ k, k ≠ ctx.key → (runOracleAmm c pid ms sg ix).accts k = c.accts k)

/-! ### Promise A4: Rejection on Bad Auth, Bad Portfolio/Leg Count, Bad Exit State, or Unknown Op -/

def OracleAmmRejectsBadAuthOrInvalidOp : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → 0 < ix.size →
    ((byteArrayRead ix 0 = 0 ∧ ∀ ctx rest, ms = ctx :: rest → ctx.key ∉ sg) ∨
     (byteArrayRead ix 0 = 2 ∧
       ((2 ≤ ix.size ∧ byteArrayRead ix 1 ≠ 1) ∨
        ∀ ctx feedAcc lpPfl rest, ms = ctx :: feedAcc :: lpPfl :: rest →
          lpPfl.key ≠ (readAmmCtx (c.acctOrEmpty ctx.key).data).lpPfl)) ∨
     (byteArrayRead ix 0 = 3 ∧ ∀ ctx lpPfl lpOwner rest, ms = ctx :: lpPfl :: lpOwner :: rest →
        lpOwner.key ∉ sg ∨
        lpOwner.key ≠ (PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data).owner ∨
        (readAmmCtx (c.acctOrEmpty ctx.key).data).exitRequestSlot ≠ 0) ∨
     (byteArrayRead ix 0 = 4 ∧ ∀ ctx lpPfl lpOwner rest, ms = ctx :: lpPfl :: lpOwner :: rest →
        lpOwner.key ∉ sg ∨
        lpOwner.key ≠ (PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data).owner ∨
        (readAmmCtx (c.acctOrEmpty ctx.key).data).exitRequestSlot = 0) ∨
     (byteArrayRead ix 0 ≠ 0 ∧ byteArrayRead ix 0 ≠ 2 ∧
      byteArrayRead ix 0 ≠ 3 ∧ byteArrayRead ix 0 ≠ 4)) →
    oracleAmmOk c pid ms sg ix = false ∧ (runOracleAmm c pid ms sg ix).accts = c.accts

/-! ### Paired 1-to-1 Non-Vacuity Witnesses (`*NV`) -/

def OracleAmmInitPinsPortfolioMarketsAndFrameNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧ oracleAmmOk c pid ms sg ix = true

def OracleAmmQuoteAuthRiskReturnAndFrameNV : Prop :=
  ∃ c cR pid ms sg ix ixR ctx feedAcc lpPfl rest preSeq preSeqR,
    ms = ctx :: feedAcc :: lpPfl :: rest ∧
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ oracleAmmOk c pid ms sg ix = true ∧
    MatcherReturnOk c (runOracleAmm c pid ms sg ix) ctx.key ix preSeq ∧
    0 < readQuoteQty ((runOracleAmm c pid ms sg ix).acctOrEmpty ctx.key).data 0 ∧
    AgaveTxBounds cR ms sg ixR ∧ Live cR ms ∧
    0 < ixR.size ∧ byteArrayRead ixR 0 = 2 ∧ oracleAmmOk cR pid ms sg ixR = true ∧
    let legIdx := findPflLegIdx (cR.acctOrEmpty lpPfl.key).data (byteArrayReadU64 ixR 40)
    let leg := readPflLeg (cR.acctOrEmpty lpPfl.key).data legIdx
    legIdx < MAX_LEGS.toNat ∧ leg.side = SIDE_LONG ∧
    0 < leg.rawBasis ∧ leg.rawBasis < byteArrayReadU64 ixR 48 ∧
    (readAmmCtx (cR.acctOrEmpty ctx.key).data).paused = 1 ∧
    MatcherReturnOk cR (runOracleAmm cR pid ms sg ixR) ctx.key ixR preSeqR ∧
    readQuoteQty ((runOracleAmm cR pid ms sg ixR).acctOrEmpty ctx.key).data 0 = leg.rawBasis

def OracleAmmExitControlAuthCooldownAndFrameNV : Prop :=
  ∃ c3 c4 pid ms sg ix3 ix4,
    AgaveTxBounds c3 ms sg ix3 ∧ Live c3 ms ∧
    0 < ix3.size ∧ byteArrayRead ix3 0 = 3 ∧ oracleAmmOk c3 pid ms sg ix3 = true ∧
    AgaveTxBounds c4 ms sg ix4 ∧ Live c4 ms ∧
    0 < ix4.size ∧ byteArrayRead ix4 0 = 4 ∧ oracleAmmOk c4 pid ms sg ix4 = true

def OracleAmmRejectsBadAuthOrInvalidOpNV : Prop :=
  ∃ c pid ctx lpPfl lpOwner rest sg ixBad ixGood,
    let ms := ctx :: lpPfl :: lpOwner :: rest
    AgaveTxBounds c ms sg ixGood ∧ AgaveTxBounds c ms [] ixBad ∧
    0 < ixGood.size ∧ byteArrayRead ixGood 0 = 3 ∧
    0 < ixBad.size ∧ byteArrayRead ixBad 0 = 3 ∧
    oracleAmmOk c pid ms sg ixGood = true ∧
    oracleAmmOk c pid ms [] ixBad = false ∧
    (runOracleAmm c pid ms [] ixBad).accts = c.accts

/-- Master bundle for `Percolator.OracleAmmMatcher` (4 universal promises + 4 paired `*NV`). -/
def OracleAmmPromises : Prop :=
  OracleAmmInitPinsPortfolioMarketsAndFrame ∧ OracleAmmInitPinsPortfolioMarketsAndFrameNV ∧
  OracleAmmQuoteAuthRiskReturnAndFrame ∧ OracleAmmQuoteAuthRiskReturnAndFrameNV ∧
  OracleAmmExitControlAuthCooldownAndFrame ∧ OracleAmmExitControlAuthCooldownAndFrameNV ∧
  OracleAmmRejectsBadAuthOrInvalidOp ∧ OracleAmmRejectsBadAuthOrInvalidOpNV

end Percolator.Matchers.Audit
