import Percolator.Layout
import Percolator.Core.Kernels
import LeanSVM.Svm.Decl

/-!
# Percolator.Core.Impl.TradeMatcherDsl

Declarative `#128` DSL implementation for Op 23 (`IxOp.tradeWithMatcher`):
- Single-pass 6-account prefix parsing with explicit `DupRole` aliasing roles
  (`DslTrailAndMatcher.withPrefixWithDup`), eliminating the legacy double account walk
- Executable external matcher pinning (`DslTrailAndMatcher.checkMatcher`) and 0-signer
  `svm_invoke_signed` CPI-then-read (`invokeMatcher1Dsl` / `invokeMatcher3Dsl`), definitionally
  equal to `DslTrailAndMatcher.invokeMatcher`
- Declarative `DslArith` quote validation (`validateMatcherQuote`) paired with the named
  `CounterpartySpec` (`externalMatcherSpec`) for untrusted external PropAMM / matcher programs
- Bounded `MAX_LEGS = 8` market offer prep and atomic settlement loops over `Kernels.tradeCore`
  and `Kernels.tradeNettedCore` (enforcing post-trade IM and open-leg freshness)
- Zero-allocation sBPF entrypoint (`tradeWithMatcherEntry`) anchored to `tradeWithMatcherSpec`
  by kernel `rfl`.
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslTrailAndMatcher
open Percolator Percolator.Core.Kernels

/-- Prefix aliasing roles for Op 23 (`[dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx]`):
    all 6 fixed prefix slots are strictly non-duplicate (`DupRole.distinct`). -/
@[inline] def tradeMatcherRoles : Fin 6 → DupRole := fun _ => .distinct

/-- Pure return-header validity predicate for an external matcher CPI response. -/
def matcherHeaderValid (hdr : MatcherRetHeader) (reqSeq : UInt64) : Prop :=
  hdr.magic = MAGIC_MRET ∧ hdr.status = 0 ∧ hdr.seq = reqSeq

/-- Pure per-leg adversarial quote validity predicate enforcing price/fill bounds and
    economic buy/sell `limitPrice` protection inside core `percolator`. -/
def matcherQuoteValid (maxQty limitPrice : UInt64) (takerIsBuying : UInt8) (q : MatcherQuote) : Prop :=
  0 < q.price.toNat ∧ q.price.toNat ≤ MAX_PRICE.toNat ∧
  0 < q.size.toNat ∧ q.size.toNat ≤ maxQty.toNat ∧
  (limitPrice ≠ 0 →
    if takerIsBuying ≠ 0 then q.price.toNat ≤ limitPrice.toNat
    else limitPrice.toNat ≤ q.price.toNat)

/-- Named `CounterpartySpec` documenting the untrusted external matcher trust boundary for Op 23. -/
def externalMatcherSpec (maxQty limitPrice : UInt64) (takerIsBuying : UInt8) :
    CounterpartySpec MatcherQuote where
  label := "ExternalPropAmmMatcher"
  quoteRel := fun _ _ q => matcherQuoteValid maxQty limitPrice takerIsBuying q

/-- Pure `DslArith` `Scalar` validator for a single external matcher leg quote `(price, size)`. -/
@[inline] def validateMatcherQuoteRun (maxQty limitPrice : UInt64) (takerIsBuying : UInt8)
    (q : MatcherQuote) : SolanaM MatcherQuote := do
  SolanaM.require (q.price > 0 && q.price <= MAX_PRICE && q.size > 0 && q.size <= maxQty) PErr.invalidMatcher
  if limitPrice != 0 then
    if takerIsBuying != 0 then
      SolanaM.require (q.price <= limitPrice) PErr.execPriceClamp
    else
      SolanaM.require (q.price >= limitPrice) PErr.execPriceClamp
  return q

/-- Decode offer `j` `(mode, takerIsLong, maxQty, limitPrice)` from Op 23 instruction bytes. -/
def matcherOfferAt (ix : ByteArray) (j : Nat) : UInt8 × UInt8 × UInt64 × UInt64 :=
  let off := 2 + 18 * j
  (byteArrayRead ix off, byteArrayRead ix (off + 1),
   byteArrayReadU64 ix (off + 2), byteArrayReadU64 ix (off + 10))

/-- Decode post-CPI leg `j` `MatcherQuote` `(execPrice, fillQty)` from `matcherCtx` bytes. -/
def matcherLegQuoteAt (mcData : ByteArray) (j : Nat) : MatcherQuote :=
  ⟨byteArrayReadU64 mcData (16 + 16 * j), byteArrayReadU64 mcData (24 + 16 * j)⟩

/-- Economic buy/sell direction flag for taker on an Op 23 offer `(mode, takerIsLong)`. -/
def takerIsBuyingOf (mode takerIsLong : UInt8) : UInt8 :=
  if (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0) then 1 else 0

/-- Per-leg quote validity bound against the named `CounterpartySpec` (`externalMatcherSpec`). -/
def matcherQuoteBound (ix mcData : ByteArray) (j : Nat) : Prop :=
  let (mode, takerIsLong, maxQty, limitPrice) := matcherOfferAt ix j
  (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧
  (externalMatcherSpec maxQty limitPrice (takerIsBuyingOf mode takerIsLong)).quoteRel
    (fun _ => 0) (fun _ => 0) (matcherLegQuoteAt mcData j)

/-- Post-trade initial-margin sufficiency (`totalIm ≤ capital + totalLockedMm`). -/
def pflImOk (p : PortfolioHeader) : Prop :=
  p.totalIm.toNat ≤ p.capital.toNat + p.totalLockedMm.toNat

/-- Canonical account metadata list for Op 23 (`TradeWithMatcher`) over `mkts`. -/
def tradeWithMatcherMetas (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : Pubkey)
    (mkts : List Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨takerPfl, true⟩, ⟨takerOwner, false⟩,
   ⟨lpPfl, true⟩, ⟨matcherProg, false⟩, ⟨matcherCtx, true⟩] ++
    mkts.map fun m => ⟨m, true⟩

/-- Canonical 20-byte single-market (`k = 1`) instruction data for Op 23 (`TradeWithMatcher`). -/
def tradeWithMatcherSingleIx (mode takerIsLong : UInt8) (maxQty limitPrice : UInt64) : ByteArray :=
  ⟨⟨[IxOp.tradeWithMatcher, 1, mode, takerIsLong] ++
    u64ToLeBytes maxQty ++ u64ToLeBytes limitPrice⟩⟩

/-- Canonical Op 23 DEX 5-bucket ledger view (`DslLedger.LedgerSpec`) over `[dexKey]`. -/
def dexBucketLedger (dexKey : Pubkey) : DslLedger.LedgerSpec where
  keys := [dexKey]
  nodup := by simp
  contrib := fun _ o => match o with
    | none => 0
    | some a =>
      let d := Dex.readBytes a.data
      d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
        d.totalRewards.toNat + d.totalBuffer.toNat

/-- Validate external matcher return header (`magic`, `status == 0`, `seq == reqSeq`). -/
def validateMatcherHeaderDsl (mcData reqSeq : UInt64) : SolanaM Unit := do
  let retMagic ← MatcherRetHeader.get_magic mcData
  let retStatus ← MatcherRetHeader.get_status mcData
  let retSeq ← MatcherRetHeader.get_seq mcData
  SolanaM.require (retMagic == MAGIC_MRET && retStatus == 0 && retSeq == reqSeq) PErr.invalidMatcher

/-- Read and validate a single `(execPrice, fillQty)` quote at `legRetPtr[0..16]`. -/
def validateMatcherLegDsl (legRetPtr maxQty limitPrice : UInt64) (takerIsBuying : UInt8) :
    SolanaM (UInt64 × UInt64) := do
  let execPrice ← loadU64 legRetPtr 0
  let fillQty ← loadU64 legRetPtr 8
  let q ← validateMatcherQuoteRun maxQty limitPrice takerIsBuying ⟨execPrice, fillQty⟩
  return (q.price, q.size)

/-- Outlined 1-account 0-signer matcher CPI (`[matcherCtx (W=1, S=0)]`), defeq to `invokeMatcher 112`. -/
@[noinline] def invokeMatcher1Dsl (matcherProg matcherCtx reqPtr reqLen : Ptr) : SolanaM Unit :=
  svm_invoke_signed matcherProg { ptr := reqPtr, len := reqLen }
    metas [(matcherCtx, 1, 0)]
    infos [matcherCtx]
    seeds 0 0

/-- Outlined 3-account 0-signer matcher CPI (`[matcherCtx (W=1), extraAcc (R), lpPfl (R)]`),
    defeq to `invokeMatcher 256`. -/
@[noinline] def invokeMatcher3Dsl (matcherProg matcherCtx extraAcc lpPfl reqPtr reqLen : Ptr) :
    SolanaM Unit :=
  svm_invoke_signed matcherProg { ptr := reqPtr, len := reqLen }
    metas [(matcherCtx, 1, 0), (extraAcc, 0, 0), (lpPfl, 0, 0)]
    infos [matcherCtx, extraAcc, lpPfl]
    seeds 0 0

/-- Verify `mid` does not duplicate any previously validated market `0..j-1` in `mktArr`. -/
def checkDistinctMarketIdDsl (mktArr : Ptr) (mid j count : UInt64) : SolanaM Unit := do
  if h : j < count then
    let prevMkt ← loadU64 mktArr (j * 8)
    let prevMid ← Market.get_marketId (AccountView.dataPtr prevMkt)
    SolanaM.require (prevMid != mid) PErr.aliasedAccounts
    checkDistinctMarketIdDsl mktArr mid (j + 1) count
  else
    return ()
termination_by (count.toNat - j.toNat)
decreasing_by
  have hlt := UInt64.lt_iff_toNat_lt.mp h
  have hc := count.toNat_lt
  have hadd : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Helper showing `(i + 1).toNat = i.toNat + 1` for bounded leg indices `i < MAX_LEGS`. -/
private theorem leg_step_lt {i : UInt64} (h : i < MAX_LEGS) :
    MAX_LEGS.toNat - (i + 1).toNat < MAX_LEGS.toNat - i.toNat := by
  have hlt := UInt64.lt_iff_toNat_lt.mp h
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Validate `k` trailing market accounts and serialize all `k` offers into `reqBuf` in one pass. -/
def prepOffersLoopDsl (curMkt ctxBuf : Ptr) (i : UInt64) : SolanaM Ptr := do
  if h : i < MAX_LEGS then
    let k ← loadU64 ctxBuf 40
    if i < k then
      let dexKeyPtr ← loadU64 ctxBuf 0
      let progId ← loadU64 ctxBuf 8
      let ixPtr ← loadU64 ctxBuf 16
      let mktArr ← loadU64 ctxBuf 24
      let reqBuf ← loadU64 ctxBuf 32
      SolanaM.require (← isNonDupAcc curMkt) PErr.aliasedAccounts
      requireWritable curMkt
      checkOwnedMagic curMkt progId MktOff.size MAGIC_MARKET PErr.invalidMagic
      let mData := AccountView.dataPtr curMkt
      Market.require_dex mData dexKeyPtr PErr.dexMismatch
      let mid ← Market.get_marketId mData
      checkDistinctMarketIdDsl mktArr mid 0 i
      storeU64 mktArr (i * 8) curMkt
      let ixOff := 2 + i * 18
      let mode ← loadU8 ixPtr ixOff
      let takerIsLong ← loadU8 ixPtr (ixOff + 1)
      let maxQty ← loadU64 ixPtr (ixOff + 2)
      let limitPrice ← loadU64 ixPtr (ixOff + 10)
      SolanaM.require ((mode == 0 || mode == 1 || mode == 4) && maxQty > 0) PErr.invalidParams
      let rOff := reqBuf + 32 + i * 48
      let adlL ← Market.get_adlLong mData
      let adlS ← Market.get_adlShort mData
      let adlActive : Bool := adlL < ADL_ONE || adlS < ADL_ONE
      let curSlot ← loadU64 ctxBuf 48
      let st ← Market.get_status mData
      let lastSlot ← Market.get_lastOracleSlot mData
      let maxStale ← Market.get_maxStaleness mData
      let staleOrWindDown : Bool :=
        st != STATUS_ACTIVE || (curSlot >= lastSlot && curSlot - lastSlot > maxStale)
      let sameSlotOracle : Bool := lastSlot == curSlot
      let mktFlags : UInt8 := (if staleOrWindDown then 1 else 0) |||
        (if adlActive then 2 else 0) ||| (if sameSlotOracle then 4 else 0)
      storeU8 rOff 0 mode
      storeU8 rOff 1 takerIsLong
      storeU8 rOff 2 mktFlags
      storeU64 rOff 8 mid
      storeU64 rOff 16 maxQty
      storeU64 rOff 24 limitPrice
      storeU64 rOff 32 (← Market.get_markPrice mData)
      let imBps ← Market.get_imBps mData
      let mmBps ← Market.get_mmBps mData
      storeU64 rOff 40 (imBps - mmBps)
      let nxt ← AccountView.nextCursor curMkt
      prepOffersLoopDsl nxt ctxBuf (i + 1)
    else
      return curMkt
  else
    return curMkt
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by exact leg_step_lt h

/-- Validate and settle all `k` PropAMM quotes atomically via `tradeCore` / `tradeNettedCore`
    (enforcing post-trade IM and open-leg freshness). -/
def settleOffersLoopDsl (dData takerData lpData ctxBuf : Ptr) (i : UInt64) : SolanaM Unit := do
  if _h : i < MAX_LEGS then
    let k ← loadU64 ctxBuf 24
    if i < k then
      let ixPtr ← loadU64 ctxBuf 0
      let mktArr ← loadU64 ctxBuf 8
      let mcData ← loadU64 ctxBuf 16
      let argsBuf ← loadU64 ctxBuf 32
      let mkt ← loadU64 mktArr (i * 8)
      let ixOff := 2 + i * 18
      let mode ← loadU8 ixPtr ixOff
      let takerIsLong ← loadU8 ixPtr (ixOff + 1)
      let maxQty ← loadU64 ixPtr (ixOff + 2)
      let limitPrice ← loadU64 ixPtr (ixOff + 10)
      let takerIsBuying : UInt8 :=
        if (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0) then 1 else 0
      let (execPrice, fillQty) ← validateMatcherLegDsl
        (mcData + 16 + i * 16) maxQty limitPrice takerIsBuying
      let fLData := if takerIsLong != 0 then takerData else lpData
      let fSData := if takerIsLong != 0 then lpData else takerData
      storeU64 argsBuf 0 (AccountView.keyPtr mkt)
      storeU64 argsBuf 8 mode.toUInt64
      storeU8 argsBuf 9 (if limitPrice != 0 then 1 else 0)
      storeU64 argsBuf 16 fillQty
      storeU64 argsBuf 24 execPrice
      if mode == 4 then
        tradeNettedCore dData (AccountView.dataPtr mkt) fLData fSData argsBuf
      else
        tradeCore dData (AccountView.dataPtr mkt) fLData fSData argsBuf
      settleOffersLoopDsl dData takerData lpData ctxBuf (i + 1)
    else
      return ()
  else
    return ()
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by exact leg_step_lt _h

/-- Shared post-prefix body of Op 23 (`IxOp.tradeWithMatcher`) over 6 validated prefix accounts
    and trailing market/extra account cursor `(trailStart, trailCnt)`. -/
@[inline] def tradeWithMatcherBody (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
    (trailStart n : UInt64) (ix : IxData) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 7 && ix.len >= 20) Err.invalidInstructionData
  let mktArr ← stackAlloc 64
  let reqBuf ← stackAlloc 416
  let ctxBuf ← stackAlloc 56
  let k8 ← loadU8 ix.ptr 1
  storeU64 ctxBuf 40 k8.toUInt64
  let k ← loadU64 ctxBuf 40
  SolanaM.require (k >= 1 && k <= MAX_LEGS) PErr.invalidParams
  SolanaM.require (n >= 6 + k) Err.notEnoughAccountKeys
  SolanaM.require (ix.len >= 2 + k * 18) Err.invalidInstructionData
  requireSigner takerOwner
  requireWritable dex
  requireWritable takerPfl
  requireWritable lpPfl
  requireWritable matcherCtx
  requireKeyNe (AccountView.keyPtr takerPfl) (AccountView.keyPtr lpPfl) PErr.aliasedAccounts
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic takerPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  checkOwnedMagic lpPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let takerData := AccountView.dataPtr takerPfl
  let lpData := AccountView.dataPtr lpPfl
  PortfolioHeader.require_dex takerData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex lpData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_owner takerData (AccountView.keyPtr takerOwner) PErr.ownerMismatch
  SolanaM.require (!(← pubkeyIsZero (PortfolioHeader.ptr_matcherCtx lpData))) PErr.invalidMatcher
  PortfolioHeader.require_matcherCtx lpData (AccountView.keyPtr matcherCtx) PErr.invalidMatcher
  checkMatcher matcherProg matcherCtx progId PErr.invalidMatcher
  SolanaM.require ((← AccountView.dataLen matcherCtx) >= 16 + k * 16) PErr.invalidMatcher
  let mcData := AccountView.dataPtr matcherCtx
  let preSeq ← MatcherRetHeader.get_seq mcData
  let reqSeq := preSeq + 1
  let curSlot ← Kernels.getClockSlot
  storeU8 reqBuf 0 2
  storeU8 reqBuf 1 k8
  storeU64 reqBuf 8 (← PortfolioHeader.get_capital lpData)
  storeU64 reqBuf 16 curSlot
  storeU64 reqBuf 24 reqSeq
  storeU64 ctxBuf 0 (AccountView.keyPtr dex)
  storeU64 ctxBuf 8 progId
  storeU64 ctxBuf 16 ix.ptr
  storeU64 ctxBuf 24 mktArr
  storeU64 ctxBuf 32 reqBuf
  storeU64 ctxBuf 40 k
  storeU64 ctxBuf 48 curSlot
  let afterMkts ← prepOffersLoopDsl trailStart ctxBuf 0
  let reqLen := 32 + k * 48
  if n >= 7 + k then
    SolanaM.require (← isNonDupAcc afterMkts) PErr.aliasedAccounts
    invokeMatcher3Dsl matcherProg matcherCtx afterMkts lpPfl reqBuf reqLen
  else
    invokeMatcher1Dsl matcherProg matcherCtx reqBuf reqLen
  validateMatcherHeaderDsl mcData reqSeq
  let extraCnt := if n > 6 + k then n - (6 + k) else 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 progId
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 k
  storeU64 freshCtx 24 afterMkts
  storeU64 freshCtx 32 extraCnt
  let argsBuf ← stackAlloc 40
  storeU64 argsBuf 32 freshCtx
  storeU64 ctxBuf 0 ix.ptr
  storeU64 ctxBuf 8 mktArr
  storeU64 ctxBuf 16 mcData
  storeU64 ctxBuf 24 k
  storeU64 ctxBuf 32 argsBuf
  settleOffersLoopDsl dData takerData lpData ctxBuf 0

/-- Declarative Op 23 (`IxOp.tradeWithMatcher`) specification over `#128` `withPrefixWithDup`
    + `checkMatcher` + 0-signer `invokeMatcher` CPI-then-read + bounded `MAX_LEGS` loops. -/
@[inline] def tradeWithMatcherSpec (input : Ptr) : SolanaM Unit :=
  withPrefixWithDup 6 tradeMatcherRoles input PErr.aliasedAccounts
    fun accs trailStart trailCnt ix progId =>
      tradeWithMatcherBody (accs 0) (accs 1) (accs 2) (accs 3) (accs 4) (accs 5)
        trailStart (trailCnt + 6) ix progId

/-- Outlined wrapper over `Input.skipAccounts` keeping its loop out of `tradeWithMatcherEntry`
    so `SpillSafe` and `--certify` complete in seconds without join-point fan-in blowup. -/
@[noinline] def skipTrailAccountsDsl (cursor rem : UInt64) : SolanaM Ptr :=
  Input.skipAccounts cursor rem

/-- Zero-allocation flat-unrolled Op 23 entrypoint (eliminating `walkDupPrefix`'s dead `else 0`
    `ite` ladders for sBPF `TraceSpillSafe` + minimal CU). -/
def tradeWithMatcherEntry (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= UInt64.ofNat 6) Err.notEnoughAccountKeys
  let c0 := Input.firstAccount input
  let dex ← AccountView.requireNonDup c0 PErr.aliasedAccounts >>= fun _ => pure c0
  let c1 ← AccountView.nextCursor c0
  let takerPfl ← AccountView.requireNonDup c1 PErr.aliasedAccounts >>= fun _ => pure c1
  let c2 ← AccountView.nextCursor c1
  let takerOwner ← AccountView.requireNonDup c2 PErr.aliasedAccounts >>= fun _ => pure c2
  let c3 ← AccountView.nextCursor c2
  let lpPfl ← AccountView.requireNonDup c3 PErr.aliasedAccounts >>= fun _ => pure c3
  let c4 ← AccountView.nextCursor c3
  let matcherProg ← AccountView.requireNonDup c4 PErr.aliasedAccounts >>= fun _ => pure c4
  let c5 ← AccountView.nextCursor c4
  let matcherCtx ← AccountView.requireNonDup c5 PErr.aliasedAccounts >>= fun _ => pure c5
  let trailStart ← AccountView.nextCursor c5
  let after ← skipTrailAccountsDsl trailStart (n - UInt64.ofNat 6)
  let ixLen ← rawLoadU64 after
  tradeWithMatcherBody dex takerPfl takerOwner lpPfl matcherProg matcherCtx
    trailStart n { ptr := after + 8, len := ixLen } (after + 8 + ixLen)

theorem tradeWithMatcherEntry_eq (input : Ptr) :
    tradeWithMatcherEntry input = tradeWithMatcherSpec input := by
  funext s
  unfold tradeWithMatcherEntry tradeWithMatcherSpec withPrefixWithDup skipTrailAccountsDsl
  simp only [Bind.bind, SolanaM.bind]
  cases Input.numAccounts input s with
  | err _ _ => rfl
  | ok n s' =>
    by_cases hge : n ≥ UInt64.ofNat 6
    · have hsub : n - UInt64.ofNat 6 + 6 = n := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hge]
        have hn := n.toNat_lt
        have hle := UInt64.le_iff_toNat_le.mp hge
        have h6 : (UInt64.ofNat 6).toNat = 6 := rfl
        have h6' : (6 : UInt64).toNat = 6 := rfl
        rw [h6] at hle ⊢
        rw [h6', Nat.sub_add_cancel hle, Nat.mod_eq_of_lt hn])
      simp only [SolanaM.require, hge, decide_true, ↓reduceIte, SolanaM.pure, hsub]
      rfl
    · simp only [SolanaM.require, hge, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]

end Percolator.Core.Impl
