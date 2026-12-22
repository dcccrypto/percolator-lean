import LeanSVM.Verify.SymExec
import LeanSVM.Verify.StructFrameAuto
import Percolator.Core.TradeAndLiqOps
import Percolator.Verify.AbstractKernelSpecs
import Percolator.Verify.ClaimResolvedDslSpec
/-! Successful executions of the typed trading handlers, at the states where handlers read/write:
quote validation, freshness walks, the IM check and the `handleTrade` signer prefix. -/
namespace Percolator.Verify.AbstractTradeAndLiqSpecs
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open WireAuto.CpiBufAuto Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
scoped macro "peel " h:ident " with " v:rcasesPat st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
scoped macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
theorem ifRun {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    {s t : SvmState} {v : α} (h : (if p then a else b) s = .ok v t) : (p ∧ a s = .ok v t) ∨ (¬ p ∧ b s = .ok v t) :=
  if hp : p then .inl ⟨hp, by simpa only [ite_eq_left hp] using h⟩
  else .inr ⟨hp, by simpa only [ite_eq_right hp] using h⟩
/-- A typed view of the portfolio slot at the runtime address. -/
abbrev legAt (s : SvmState) (portfolio i : Ptr) : Leg := portfolioLayout.readSlot s portfolio i
theorem nextIndex {i : UInt64} (hi : i.toNat < 8) : (i + 1).toNat = i.toNat + 1 :=
  Percolator.Core.Kernels.Specs.succ_toNat hi
/-- The quote header in any successful validation has the requested sequence. -/
theorem matcherHeader_valid {p seq : UInt64} {s t : SvmState} (h : validateMatcherHeader p seq s = .ok () t) :
    let hdr := MatcherRetHeader.read s p
    hdr.magic = MAGIC_MRET ∧ hdr.status = 0 ∧ hdr.seq = seq ∧ t = s := by
  svm_symexec h using [validateMatcherHeader]
  exact ⟨hreq.1.1, hreq.1.2, hreq.2, hpost⟩
/-- Exact bounds, including the economic buy/sell limit, on a returned quote. -/
theorem matcherLeg_valid {p maxQty limitPrice : UInt64} {buy : UInt8} {price qty : UInt64} {s t : SvmState}
    (h : validateMatcherLeg p maxQty limitPrice buy s = .ok (price, qty) t) :
    price = s.readU64 (p + 0) ∧ qty = s.readU64 (p + 8) ∧ 0 < price ∧ price ≤ MAX_PRICE ∧ 0 < qty ∧
    qty ≤ maxQty ∧ (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) ∧
    (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) ∧ t = s := by
  svm_symexec +split h using [validateMatcherLeg]
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    refine ⟨rfl, rfl, hreq.1.1.1, hreq.1.1.2, hreq.1.2, hreq.2, ?_, ?_, hpost⟩
    all_goals first | exact fun _ _ => hreq_1 | exact fun hl _ => absurd hl hc | exact fun _ hb => absurd hb hc_1
open Percolator.Core.Kernels.Specs (succ_toNat lt8_of_not_ge ge8_of_ge)
theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := by
  intro s r t h
  unfold findMktInArrLoop at h
  svm_symexec +split h
  all_goals first | exact hpost | exact findMktInArrLoop_pure mktArr lpKey (i + 1) count s r t h
termination_by count.toNat - i.toNat
decreasing_by all_goals svm_u64_arith
/-- Trailing market lookup reads memory and identifies a matching canonical slot on a hit. -/
theorem findMktInTrailLoop_readback {cur key count m : Ptr} {s t : SvmState}
    (h : findMktInTrailLoop cur key count s = .ok m t) :
    t = s ∧ (m ≠ 0 → accKey s m = readPubkey s key ∧ s.mem m = ABI.nonDupMarker) := by
  unfold findMktInTrailLoop at h
  svm_symexec +split h
  all_goals first
    | exact findMktInTrailLoop_readback h
    | exact ⟨hpost, fun hn => absurd hret hn⟩
    | exact ⟨hpost, fun _ => hret ▸ ⟨hc_2, hc_1⟩⟩
termination_by count.toNat
decreasing_by all_goals svm_u64_arith
private theorem verifyLegMktFresh_rule {pflData lp freshCtx curSlot : UInt64} {rl : Bool} {s s' : SvmState}
    (h : verifyLegMktFresh pflData lp freshCtx curSlot rl s = .ok () s')
    (hSp : StackRoom s (if rl then 40 else 24)) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' (if rl then 40 else 24) := by
  unfold verifyLegMktFresh verifyLegFreshAgainstMkt at h
  cases rl
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true] at hSp h ⊢
    svm_symexec +split h using [findMktInArrLoop_pure, findMktInTrailLoop_readback, effQtyCeil, Specs.margin_frame,
      Specs.ceilSat_frame]
    all_goals
      subst_vars
      first
      | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by svm_step_compose)
      | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (.refl _ _ _)
theorem verifyLegMktFresh_spec (pflData lp freshCtx curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s (if requireLocked then 40 else 24))
    (hok : verifyLegMktFresh pflData lp freshCtx curSlot requireLocked s = .ok () s') :
    KernelSpecs.AccMemUnchanged s s' ∧ StackStep s s' (if requireLocked then 40 else 24) := by
  have ⟨frame, stack⟩ := verifyLegMktFresh_rule hok hSp
  exact ⟨fun x hx => frame.mem x (not_or_intro (fun lt => hx (Nat.lt_of_lt_of_le lt hSp.2)) id), stack⟩
/-- Freshness of leg `j` of `p` at `s`, as enforced by one `checkAllLegsFreshLoop` iteration. -/
private def LegFreshAt (s : SvmState) (p cur j : UInt64) (rl : Bool) : Prop :=
  let L := Leg.read s (legPtrAt p j)
  L.active ≠ 0 → L.side ≠ SIDE_FLAT →
    L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm)
theorem freshLoop_frame {p : Ptr} (pf : portfolioLayout.frame p)
    (fc cur idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((8 - idx.toNat) * if rl then 40 else 24))
    (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    AccountFrameAuto.StepFrame (fun _ => False) ((8 - idx.toNat) * if rl then 40 else 24) s s' ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let L := Leg.read s' (legPtrAt p j)
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
        L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) := by
  induction idx using checkAllLegsFreshLoop.induct p generalizing s with
  | case1 idx hge =>
    rw [checkAllLegsFreshLoop, dite_eq_left hge] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨AccountFrameAuto.StepFrame.refl _ _ _, fun j hj hj8 => absurd (ge8_of_ge hge) (by omega)⟩
  | case2 idx hlt ih =>
    have h8 := lt8_of_not_ge hlt
    have hs := succ_toNat h8
    have room : StackRoom s (if rl then 40 else 24) := hSp.mono (by grind)
    have hfin {sMid} (hMid : AccountFrameAuto.StepFrame (fun _ => False) (if rl then 40 else 24) s sMid)
        (hNext : checkAllLegsFreshLoop p fc cur (idx + 1) rl sMid = .ok () s') (hIdx : LegFreshAt s p cur idx rl) := by
      obtain ⟨hRest, hAll⟩ := ih (hMid.stack.room_after (hSp.mono (by grind))) hNext
      have hTot := (hMid.trans_same hRest).relax (k₂ := (8 - idx.toNat) * if rl then 40 else 24) (by grind)
      have valid : SpanValid (legPtrAt p idx) Leg.size := portfolioLayout.slot_spanValid pf h8
      have eq := Leg.read_eq_of_mem_agree valid (hTot.accMemUnchanged (Nat.le_trans hSp.2 valid.1) (fun _ _ => id))
      have here : LegFreshAt s' p cur idx rl := by simpa only [LegFreshAt, ← eq] using hIdx
      exact And.intro hTot (Specs.legRange_step (Q := fun j => LegFreshAt s' p cur j rl) h8 here hAll)
    rw [checkAllLegsFreshLoop, dite_eq_right hlt] at h
    svm_symexec +split h using [verifyLegMktFresh_rule]
    all_goals
      apply hfin (by svm_step_compose) h
      first
      | exact fun hA => absurd hA ‹_›
      | exact fun _ hS => absurd hS ‹_›
      | exact fun _ _ => ⟨‹_›, fun _ => ‹_›⟩
      | exact fun _ _ => ⟨‹_›, fun hr => absurd hr ‹_›⟩
/-- On a portfolio account, the per-index observations refer to a single
snapshot whenever the freshness loop has its stack budget. -/
theorem checkAllLegsFreshLoop_snapshot {portfolio context slot : Ptr} {locked : Bool}
    {s post : SvmState} (hp : portfolioLayout.frame portfolio) (room : StackRoom s (if locked then 320 else 192))
    (h : checkAllLegsFreshLoop portfolio context slot 0 locked s = .ok () post) :
    ∀ j : UInt64, j.toNat < 8 → (legAt s portfolio j).active ≠ 0 →
    (legAt s portfolio j).side ≠ SIDE_FLAT → (legAt s portfolio j).lastRefreshSlot = slot :=
  fun j hj ha hs => by
    have ⟨frame, visited⟩ := freshLoop_frame hp context slot 0 locked (room.mono (by grind)) h
    have valid := portfolioLayout.slot_spanValid hp hj
    have eq := Leg.read_eq_of_mem_agree valid (frame.accMemUnchanged (Nat.le_trans room.2 valid.1) (fun _ _ => id))
    change legAt post portfolio j = legAt s portfolio j at eq
    rw [← eq] at ha hs ⊢
    exact (visited j (Nat.zero_le _) hj ha hs).1
/-- Successful IM checking yields the exact capital inequality on the header
read after the freshness walk. -/
theorem requirePortfolioIm_header {portfolio context slot : Ptr} {s post : SvmState}
    (h : requirePortfolioIm portfolio context slot s = .ok () post) :
    checkAllLegsFreshLoop portfolio context slot 0 true s = .ok () post ∧
    (PortfolioHeader.read post portfolio).totalIm.toNat ≤ (PortfolioHeader.read post portfolio).capital.toNat +
    (PortfolioHeader.read post portfolio).totalLockedMm.toNat := by
  unfold requirePortfolioIm at h
  peel h with ⟨⟩ checked hFresh
  svm_symexec h
  exact hpost ▸ ⟨hFresh, Specs.u64_add_toNat hadd ▸ UInt64.le_iff_toNat_le.mp hreq⟩
private theorem ta_mdc {β : Type} {a b d : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (mulDiv64Ceil a b d >>= f) s = .ok r s') : ∃ q s₁, f q s₁ = .ok r s' :=
  let ⟨q, s₁, _, h2⟩ := (bind_ok_iff ..).mp h
  ⟨q, s₁, h2⟩
/-- An opening execution of the bilateral core runs both IM checks after
crediting both legs. This applies to a mode-zero matcher settlement. -/
theorem tradeCore_openImChecks {dex market long short args : Ptr} {s post : SvmState}
    (mode : s.readU8 (args + TradeArgs.modeOff) = 0) (h : tradeCore dex market long short args s = .ok () post) :
    ∃ (context slot : UInt64) (beforeLong beforeShort : SvmState),
    requirePortfolioIm long context slot beforeLong = .ok () beforeShort ∧
    requirePortfolioIm short context slot beforeShort = .ok () post := by
  unfold tradeCore at h
  iterate 13
    svm_symexec h using [checkOracleFresh, ta_mdc]
    skipStep h
  rcases ifRun h with ⟨hPos, h⟩ | ⟨_, h⟩
  all_goals svm_symexec h
  all_goals
    try
      have := hPos
      iterate 2 skipStep h
      svm_symexec h
    iterate 2 skipStep h
    peel h with ⟨⟩ beforeShort hLong
    exact ⟨_, _, _, beforeShort, hLong, h⟩
/-- The bilateral trail starts after the raw slot 5 cursor. Advancing from
the canonical short-owner pointer would be wrong in the self-owner case. -/
theorem tradeTrailingCursor {s pre : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {W : Ptr → Prop} (hv : ValidSerializedInput pre input specs ixLen)
    (hf : MemStackOr pre s W) (h4 : 4 < specs.length) (h5 : 5 < specs.length)
    (hFrame4 : ∀ x, inSpan (nthCursorAt input specs 4) (accHeaderSize (specs[4]'h4)) x → ¬ W x)
    (hFrame5 : ∀ x, inSpan (nthCursorAt input specs 5) (accHeaderSize (specs[5]'h5)) x → ¬ W x) : (do
        let ownerRaw ← AccountView.nextCursor (nthCursorAt input specs 4)
        AccountView.nextCursor ownerRaw) s = .ok (nthCursorAt input specs 6) s :=
  (bind_ok_iff ..).mpr ⟨_, s, (hf.validInput_cursor_readback hv h4 hFrame4).1,
    (hf.validInput_cursor_readback hv h5 hFrame5).1⟩
/-- The signer and alias checks are consequences of the handler's own successful
prefix. The short owner is stated at the logical slot, including a slot-3 stub. -/
theorem handleTrade_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {post : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (h : handleTrade ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ b : TradePrefixAccs.Bundle c metas signers ix progId, b.ownerLKey ∈ signers ∧ b.ownerSKey ∈ signers ∧
    (b.ownerSCanon.val = 5 ∨ b.ownerSCanon.val = 3) ∧ b.pflLKey ≠ b.pflSKey := by
  unfold handleTrade at h
  peel h with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid⟩ pre hParse
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := TradePrefixAccs.unpack_sound bounds hParse
  svm_symexec h
  refine ⟨b, ?_, ?_, b.ownerS_canon_cases, ?_⟩
  · exact (b.tx.slot_info b.ownerL_nonDup).2.2.2.2.2.2.2.1.mp (by assumption)
  · simpa only [TradePrefixAccs.Bundle.ownerSKey, ← b.ownerS_canon_key] using
      (b.tx.slot_info b.ownerS_canon_nonDup).2.2.2.2.2.2.2.1.mp (by assumption)
  · exact fun hEq => hkeyNe ((b.tx.lift_read_keyPtr b.pflL_nonDup).trans
      (hEq.trans (b.tx.lift_read_keyPtr b.pflS_nonDup).symm))
/-- Amount selected by the fee cap, using the checked sum read after settlement. -/
def liquidationFee (maxFee freeCap legLock : Nat) : Nat := min maxFee (freeCap + legLock)
/-- A zero fee skips the transfer. A positive fee is the exact requested SPL amount. -/
def LiquidationFeeTransfer (dex liqTok mint vault tokProg : AccountView)
    (fee : UInt64) : Prop :=
  fee = 0 ∨ ∃ (decimals bump : UInt8) (pre post : SvmState), LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint
    liqTok vault fee decimals TAG_DEX_VAULT (AccountView.keyPtr dex) bump pre = .ok () post
/-- The trailing-account block of `handleLiquidate`, verbatim from its source: from the instruction's account
count `n` and `mode`, the cursor to and the count of the accounts after the fixed ones (7, or 9 for takeover). -/
def liqTrail (n : UInt64) (mode : UInt8) (tokProg : AccountView) : SolanaM (Ptr × UInt64) :=
  if mode == 1 then do
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let lpTmp ← AccountView.nextCursor tokProg
    let loTmp ← AccountView.nextCursor lpTmp
    let tc := if n > 9 then n - 9 else 0
    let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
    pure (ts, tc)
  else do
    let tc := if n > 7 then n - 7 else 0
    let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
    pure (ts, tc)
/-- `settled` plus the one-entry market array frame that `handleLiquidate` pushes before its freshness walk. -/
def liqArrState (settled : SvmState) (mkt : Ptr) : SvmState :=
  (withStackSp settled (settled.stackSp - 8)).writeU64 (settled.stackSp - 8) mkt
/-- State of the `handleLiquidate` freshness loop: `liqArrState` plus the 40-byte loop context frame. -/
def liqFreshState (settled : SvmState) (mkt pid trail : Ptr) (trailCnt : UInt64) : SvmState :=
  let ctx := settled.stackSp - 8 - 40
  (((((withStackSp (liqArrState settled mkt) ctx).writeU64 ctx pid).writeU64 (ctx + 8)
    (settled.stackSp - 8)).writeU64 (ctx + 16) 1).writeU64 (ctx + 24) trail).writeU64 (ctx + 32) trailCnt
/-- The IM check writes only stack scratch. With its 320 bytes of stack, any portfolio header is kept. -/
theorem requirePortfolioIm_keeps {p q context slot : Ptr} {s post : SvmState} (hp : portfolioLayout.frame p)
    (hq : SpanValid q PortfolioHeader.size) (room : StackRoom s 320)
    (h : requirePortfolioIm p context slot s = .ok () post) :
    PortfolioHeader.read post q = PortfolioHeader.read s q :=
  have ⟨frame, _⟩ := freshLoop_frame hp context slot 0 true (room.mono (by grind)) (requirePortfolioIm_header h).1
  PortfolioHeader.read_eq_of_mem_agree hq (frame.accMemUnchanged (Nat.le_trans room.2 hq.1) (fun _ _ => id))
/-- The resolved dust sweep writes only the DEX and market records, so the portfolio header and all 8 legs are kept. -/
theorem sweepResolvedDust_preserves_pfl {d m p : Ptr} (pf : Specs.PFrame d m p) {s post : SvmState}
    (h : sweepResolvedDust d m s = .ok () post) :
    PortfolioHeader.read post p = PortfolioHeader.read s p ∧
    ∀ i : UInt64, i.toNat < 8 → Leg.read post (legPtrAt p i) = Leg.read s (legPtrAt p i) := by
  have f := pf.leg (i := 0) (by decide)
  have vd := pf.vd
  have vm := pf.vm
  have w : MemStackOr s post (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) := by
    unfold sweepResolvedDust at h
    svm_symexec +split h using [Percolator.Core.Kernels.pubkeyIsZero]
    all_goals
      subst_vars
      svm_dirty_frame
  refine ⟨PortfolioHeader.read_eq_of_memStackOr f.vp w fun x hx hw => hw.elim
    (fun h => not_inSpan_of_spansDisjoint f.dp hx h) fun hw => hw.elim
    (fun h => not_inSpan_of_spansDisjoint f.mp hx h) id, fun i hi => ?_⟩
  have fi := pf.leg hi
  exact Leg.read_eq_of_memStackOr fi.vl w fun x hx hw => hw.elim
    (fun h => not_inSpan_of_spansDisjoint fi.dl hx h) fun hw => hw.elim
    (fun h => not_inSpan_of_spansDisjoint fi.ml hx h) id
/-- Winner realization lowers the stack pointer by at most the 8 bytes of its one `mulDiv64`. -/
theorem realizeWinnerPnl_stack {d m p pos ret : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pos s = .ok ret t) : StackStep s t 8 := by
  svm_symexec +split h using [realizeWinnerPnl, realizeFrontedPnl]
  all_goals first
    | exact hstack
    | exact ⟨Nat.le_trans (Nat.sub_le _ _) hstack.1, hstack.2⟩
    | exact hpost ▸ StackStep.refl _ _
/-! Liquidation, resolved-claim, refresh and dead-leg handler specs, the bankruptcy-probe readback and the
matcher CPI frames. -/
open Lean in
local elab "ta_priv% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))
theorem conditionalRead {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {x y : α} {r : β} (run : (if c then a >>= f else b >>= f) s = .ok r t)
    (ha : a s = .ok x s) (hb : b s = .ok y s) : f (if c then x else y) s = .ok r t := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte, Bind.bind, SolanaM.bind, ha, hb] using run
private theorem ta_alloc {β : Type} {n : UInt64} {f : Ptr → SolanaM β} {r : β} {s s' : SvmState}
    (h : (stackAlloc n >>= f) s = .ok r s') : ∃ s₁, s₁ = withStackSp s (s.stackSp - ((n + 7) &&&
      0xFFFFFFFFFFFFFFF8)) ∧ f (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8)) s₁ = .ok r s' := by
  obtain ⟨p, s₁, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff ..).mp h1
  exact ⟨_, rfl, h2⟩
private theorem ta_k : (8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 8 ∧ (40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by
  decide
private theorem ta_xfer {β : Type} {tp src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8} {tag : UInt32}
    {seed : Ptr} {bump : UInt8} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (CPI.tokenTransferCheckedSigned tp src mint dst auth amt dec tag seed bump >>= f) s = .ok r s') :
    ∃ s₁, CPI.tokenTransferCheckedSigned tp src mint dst auth amt dec tag seed bump s = .ok () s₁ :=
  let ⟨_, s₁, h1, _⟩ := (bind_ok_iff ..).mp h
  ⟨s₁, h1⟩
private theorem ta_runFee {β : Type} {dex liqTok mint vault tokProg : AccountView}
    {dec bump : UInt8} {amt : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (Percolator.Core.Impl.runLiqFeeCpi dex liqTok mint vault tokProg dec bump amt >>= f) s = .ok r s') :
    ∃ s₁, CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault amt dec TAG_DEX_VAULT
      (AccountView.keyPtr dex) bump s = .ok () s₁ :=
  ta_xfer h
private theorem ta_fee {a b m : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (if m < a + b then m else a + b).toNat = liquidationFee m.toNat a.toNat b.toNat := by
  unfold liquidationFee
  split
  all_goals u64_arith
private theorem findLeg_readOnly {f mid i found : UInt64} {s t : SvmState}
    (h : findLegLoop f mid i s = .ok found t) : t = s := (Specs.findLegLoop_spec _ _ _ _ _ _ h).1
/-- THE one symbolic execution of a successful `handleLiquidate` (Op 12), chained from `input` and `s`: the
parsed accounts, the clock sample `slot`, the leg `i` its `findLegLoop` selects, and `settled` after that leg is
settled with bankruptcy flag `mode == 0` (`mode` is instruction byte 1). `trail`/`trailCnt` are the outputs of the
source's own block `liqTrail` on the instruction's account count and mode. The freshness loop succeeds on
`liqFreshState`, the two equity sums do not overflow, the liquidatable guard holds, and the fee is capped. -/
private theorem unpackLiq7Flat_to_unpack {input : Ptr} {s parsed : SvmState}
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (h : Percolator.Core.Impl.unpackLiq7Flat input s =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed) :
    LiquidateBaseAccs.unpack input s =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed := by
  unfold Percolator.Core.Impl.unpackLiq7Flat LeanSVM.Verify.DslEvent.verifiedBody at h
  svm_symexec h
  subst_vars
  unfold LiquidateBaseAccs.unpack LeanSVM.Verify.unpack7 LeanSVM.Input.parseStrict7 LeanSVM.Input.parse7
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, LeanSVM.Input.numAccounts,
    LeanSVM.SolanaM.require, LeanSVM.rawLoadU64, hreq, decide_true, ↓reduceIte,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hskipAccounts,
    hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3, hrequireNonDup_4,
    hrequireNonDup_5, hrequireNonDup_6]
  exact congrArg (fun x => SvmStep.ok x parsed) hret.symm

private theorem checkLiqStateDsl_ok {dex mkt pfl : AccountView} {pid mid : UInt64} {s t : SvmState}
    (h : Percolator.Core.Impl.checkLiqStateDsl dex mkt pfl pid s = .ok mid t) :
    t = s ∧ mid = s.readU64 (mkt.dataPtr + Market.marketIdOff) := by
  unfold Percolator.Core.Impl.checkLiqStateDsl LeanSVM.Verify.DslEvent.verifiedBody at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h
  svm_symexec h
  subst_vars
  exact ⟨rfl, rfl⟩

private theorem checkLiqCustodyDsl_ok {dex liqTok mint vault tokProg : AccountView} {s t : SvmState}
    (h : Percolator.Core.Impl.checkLiqCustodyDsl dex liqTok mint vault tokProg s = .ok () t) :
    t = s := by
  unfold Percolator.Core.Impl.checkLiqCustodyDsl LeanSVM.Verify.DslEvent.verifiedBody at h
  have h3 : (3 : Fin 5).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3] at h
  obtain ⟨_, s0, hTok, hRest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEq, _⟩ := (LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp hTok
  have hS0 : s0 = s := hEq
  subst hS0
  svm_symexec hRest
  subst_vars
  rfl

private theorem handleLiquidate_prefix_ok {input : Ptr} {s post : SvmState}
    (h : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed clockPost settled : SvmState) (slot i shortfall : UInt64),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed ∧
      Percolator.Core.Kernels.getClockSlot parsed = .ok slot clockPost ∧
      findLegLoop victim.dataPtr (parsed.readU64 (mkt.dataPtr + Market.marketIdOff)) 0 clockPost = .ok i clockPost ∧
      i < MAX_LEGS ∧
      settleAndRefreshLeg dex.dataPtr mkt.dataPtr victim.dataPtr i slot
        ((if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) == 0) clockPost = .ok shortfall settled ∧
      let mode := if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0
      let reqQty := if slice.len >= 2 + 8 then parsed.readU64 (slice.ptr + 2) else 0
      let n := parsed.readU64 input
      let lp := legPtrAt victim.dataPtr i
      let side := clockPost.readU8 (lp + Leg.sideOff)
      let rawB := clockPost.readU64 (lp + Leg.rawBasisOff)
      (do
        let freeCap ← PortfolioHeader.get_capital victim.dataPtr
        let legLock ← Leg.get_lockedMm lp
        let posPnl ← Leg.get_posPnl lp
        let rawClose :=
          if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB
          else reqQty
        let remRaw := rawB - rawClose
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mkt
        let (trailStart, trailCnt) ← if mode == 1 then do
            SolanaM.require (n >= 9) Err.notEnoughAccountKeys
            let lpTmp ← AccountView.nextCursor tokProg
            let loTmp ← AccountView.nextCursor lpTmp
            let tc := if n > 9 then n - 9 else 0
            let ts ← if tc > 0 then AccountView.nextCursor loTmp else Pure.pure 0
            Pure.pure (ts, tc)
          else do
            let tc := if n > 7 then n - 7 else 0
            let ts ← if tc > 0 then AccountView.nextCursor tokProg else Pure.pure 0
            Pure.pure (ts, tc)
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 trailCnt
        checkAllLegsFreshLoop victim.dataPtr freshCtx slot 0 false
        let availCap ← checkedAdd64 freeCap legLock
        if shortfall == 0 then
          let totMm ← sumPortfolioMmLoop victim.dataPtr 0 0
          let portEq ← sumPortfolioEqLoop victim.dataPtr freshCtx slot 0 freeCap
          SolanaM.require (portEq < totMm) PErr.positionHealthy
        SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
        let markP ← Market.get_markPrice mkt.dataPtr
        let closeEff ← sideEffQty mkt.dataPtr side rawClose
        let notional ← mulDiv64Ceil closeEff markP POS_SCALE
        let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps mkt.dataPtr) BPS_DEN
        let liqFee := if maxFee < availCap then maxFee else availCap
        if remRaw > 0 then
          let minMm ← Market.get_minMm mkt.dataPtr
          let mmBps ← Market.get_mmBps mkt.dataPtr
          let isLong := side == SIDE_LONG
          let oiSide ← loadU64 mkt.dataPtr (if isLong then Market.oiLongOff else Market.oiShortOff)
          let rawSide ← loadU64 mkt.dataPtr (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
          let remEff ← effQtyCeil remRaw oiSide rawSide
          let remCap ← legCloseCap remRaw oiSide rawSide
          let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide markP mmBps minMm
          let postAvail := availCap - liqFee
          let postEq ← checkedAdd64 postAvail posPnl
          SolanaM.require (remCap > 0 && remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm)
            PErr.invalidParams
        if liqFee > 0 then
          let feeFree := if liqFee < freeCap then liqFee else freeCap
          let feeLock := liqFee - feeFree
          if feeFree > 0 then PortfolioHeader.set_capital victim.dataPtr (freeCap - feeFree)
          if feeLock > 0 then
            Leg.set_lockedMm lp (legLock - feeLock)
            let _ ← PortfolioHeader.sub_totalLockedMm victim.dataPtr feeLock
          let _ ← Dex.sub_totalCapital dex.dataPtr liqFee
          let _ ← Dex.sub_vaultBalance dex.dataPtr liqFee
          let dec ← Dex.get_decimals dex.dataPtr
          let bump ← Dex.get_vaultBump dex.dataPtr
          Percolator.Core.Impl.runLiqFeeCpi dex liqTok mint vault tokProg dec bump liqFee
        if mode == 1 then
          SolanaM.require (shortfall == 0) PErr.insufficientMargin
          SolanaM.require (n >= 9) Err.notEnoughAccountKeys
          let liqPfl ← AccountView.nextCursor tokProg
          let liqOwner ← AccountView.nextCursor liqPfl
          AccountView.requireNonDup liqPfl PErr.aliasedAccounts
          AccountView.requireNonDup liqOwner PErr.aliasedAccounts
          AccountView.requireSigner liqOwner
          AccountView.requireWritable liqPfl
          requireKeyNe (AccountView.keyPtr victim) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
          checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
          let lData := AccountView.dataPtr liqPfl
          PortfolioHeader.require_dex lData (AccountView.keyPtr dex) PErr.dexMismatch
          PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
          let oiSide ← if side == SIDE_LONG then Market.get_oiLong mkt.dataPtr else Market.get_oiShort mkt.dataPtr
          SolanaM.require (oiSide > 0) PErr.adlHaircutActive
          let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt)
            (parsed.readU64 (mkt.dataPtr + Market.marketIdOff))
          let liqSide ← Leg.get_side (legPtrAt lData liqSlot)
          SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
          let _ ← settleAndRefreshLeg dex.dataPtr mkt.dataPtr lData liqSlot slot false
          creditLegRaw mkt.dataPtr lData liqSlot side rawClose slot
          requirePortfolioIm lData freshCtx slot
        else
          if (← Market.get_status mkt.dataPtr) == STATUS_WINDDOWN then
            if side == SIDE_LONG then
              closeSingleLegSide mkt.dataPtr Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
            else
              closeSingleLegSide mkt.dataPtr Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
          else
            let oiL ← Market.get_oiLong mkt.dataPtr
            let oiS ← Market.get_oiShort mkt.dataPtr
            let rL ← Market.get_rawBasisLong mkt.dataPtr
            let rS ← Market.get_rawBasisShort mkt.dataPtr
            let minOi := if oiL < oiS then oiL else oiS
            let oiSide := if side == SIDE_LONG then oiL else oiS
            let rawSide := if side == SIDE_LONG then rL else rS
            let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
            let eff := if effProp < minOi then effProp else minOi
            let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
            let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
            let remOi := minOi - eff
            let sameSideRem := if side == SIDE_LONG then rL' else rS'
            let belowFloor :=
              (eff == minOi && sameSideRem > 0) ||
              (eff < minOi &&
               ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
                (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
            if belowFloor then
              Market.set_status mkt.dataPtr STATUS_WINDDOWN
              if side == SIDE_LONG then
                closeSingleLegSide mkt.dataPtr Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
              else
                closeSingleLegSide mkt.dataPtr Market.oiShortOff Market.rawBasisShortOff
                  Market.adlShortOff rawClose true
            else
              let oiL' := oiL - eff
              let oiS' := oiS - eff
              SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
              Market.set_oiLong mkt.dataPtr oiL'
              Market.set_oiShort mkt.dataPtr oiS'
              Market.set_rawBasisLong mkt.dataPtr rL'
              Market.set_rawBasisShort mkt.dataPtr rS'
              Market.set_adlLong mkt.dataPtr (← deriveAdlU64 oiL' rL')
              Market.set_adlShort mkt.dataPtr (← deriveAdlU64 oiS' rS')
        debitLegRaw mkt.dataPtr victim.dataPtr i rawClose slot
        freeLegIfEmpty victim.dataPtr i) settled = .ok () post := by
  unfold handleLiquidate Percolator.Core.Impl.handleLiquidateDsl at h
  peel h with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩ parsed hParse0
  have hParse := unpackLiq7Flat_to_unpack hParse0
  iterate 2
    svm_symexec h
    replace h := conditionalRead (HandlerStepAuto.step_if_bind h) rfl rfl
  peel h with mid sSt hSt
  obtain ⟨rfl, rfl⟩ := checkLiqStateDsl_ok hSt
  peel h with _ sCu hCu
  obtain rfl := checkLiqCustodyDsl_ok hCu
  peel h with slot clockPost hClock
  svm_symexec h using [Percolator.Core.Kernels.checkOracleFresh, findLeg_readOnly]
  subst_vars
  peel h with shortfall settled hSettle
  exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, _, _, settled, slot, _, shortfall,
    hParse, hClock, hfindLegLoop, by assumption, hSettle, h⟩

theorem sumPortfolioMmLoop_pure (pflData idx acc : UInt64) :
    PureM (sumPortfolioMmLoop pflData idx acc) := by
  intro s r t h
  unfold sumPortfolioMmLoop at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    exact (pure_ok_iff ..).mp h |>.2
  · rw [dite_eq_right hGe] at h
    svm_symexec +split h
    all_goals exact sumPortfolioMmLoop_pure pflData (idx + 1) _ s r t h
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals svm_u64_arith

theorem handleLiquidate_spec {input : Ptr} {s post : SvmState} (h : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid trail : Ptr)
    (parsed clockPost settled afterFresh : SvmState) (slot i shortfall trailCnt maxFee fee : UInt64),
    LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed ∧
    Percolator.Core.Kernels.getClockSlot parsed = .ok slot clockPost ∧
    findLegLoop victim.dataPtr (parsed.readU64 (mkt.dataPtr + Market.marketIdOff)) 0 clockPost = .ok i clockPost ∧
    i < MAX_LEGS ∧ settleAndRefreshLeg dex.dataPtr mkt.dataPtr victim.dataPtr i slot
      ((if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) == 0) clockPost = .ok shortfall settled ∧
    liqTrail (parsed.readU64 input) (if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) tokProg
      (liqArrState settled mkt) = .ok (trail, trailCnt) (liqArrState settled mkt) ∧
    checkAllLegsFreshLoop victim.dataPtr (settled.stackSp - 8 - 40) slot 0 false
      (liqFreshState settled mkt pid trail trailCnt) = .ok () afterFresh ∧
    (PortfolioHeader.read settled victim.dataPtr).capital.toNat + (legAt settled victim.dataPtr i).lockedMm.toNat <
      2 ^ 64 ∧
    (shortfall > 0 ∨
      ∃ totMm portEq sEq,
        sumPortfolioMmLoop victim.dataPtr 0 0 afterFresh = .ok totMm afterFresh ∧
        sumPortfolioEqLoop victim.dataPtr (settled.stackSp - 8 - 40) slot 0
          (PortfolioHeader.read settled victim.dataPtr).capital afterFresh = .ok portEq sEq ∧
        portEq < totMm) ∧
    fee.toNat = liquidationFee maxFee.toNat (PortfolioHeader.read settled victim.dataPtr).capital.toNat
      (legAt settled victim.dataPtr i).lockedMm.toNat ∧ LiquidationFeeTransfer dex liqTok mint vault tokProg fee := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, parsed, clockPost, settled, slot, slotIdx,
    shortfall, hParse, hClock, hfindLegLoop, hSlotLt, hSettle, h⟩ := handleLiquidate_prefix_ok h
  dsimp only at h
  svm_symexec +split h using [ta_alloc]
  all_goals
    subst_vars
    simp only [ta_k, UInt64.add_zero] at *
    peel h with _ afterFresh hFresh
    svm_symexec h
    rcases ifRun h with ⟨_, h⟩ | ⟨hSfNe, h⟩
    · peel h with totMm sMm hMm
      have hSmm := sumPortfolioMmLoop_pure _ _ _ _ _ _ hMm
      subst sMm
      peel h with portEq sEq hEq
      obtain ⟨hLt, h⟩ := bind_require_ok h
      svm_symexec h using [Percolator.Core.Kernels.sideEffQty]
      iterate 3 skipStep h
      peel h with maxFee s3 hM
      refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, _, parsed, clockPost, settled, afterFresh,
        slot, slotIdx, shortfall, _, maxFee, _, hParse, hClock, hfindLegLoop, hSlotLt, hSettle, ?_, hFresh, hadd,
        Or.inr ⟨totMm, portEq, sEq, hMm, hEq, of_decide_eq_true hLt⟩, ta_fee hadd, ?_⟩
      · simp [liqTrail, liqArrState, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, Pure.pure, *]
      rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      all_goals
        first
        | svm_symexec h
          iterate 3 skipStep h
          svm_symexec h
        | skip
      all_goals
        rcases ifRun h with ⟨_, h⟩ | ⟨hz, -⟩
        · rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
          case' inl => skipStep h
          all_goals
            rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
            case' inl => iterate 2 skipStep h
            all_goals
              iterate 4 skipStep h
              obtain ⟨_, hX⟩ := ta_runFee h
              exact Or.inr ⟨_, _, _, _, hX⟩
        · exact Or.inl (Percolator.Core.Kernels.Specs.u64_eq_zero_of_not_pos hz)
    · have hSfPos : shortfall > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz =>
        hSfNe (beq_iff_eq.mpr (UInt64.toNat_inj.mp hz)))
      svm_symexec h using [Percolator.Core.Kernels.sideEffQty]
      iterate 3 skipStep h
      peel h with maxFee s3 hM
      refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, _, parsed, clockPost, settled, afterFresh,
        slot, slotIdx, shortfall, _, maxFee, _, hParse, hClock, hfindLegLoop, hSlotLt, hSettle, ?_, hFresh, hadd,
        Or.inl hSfPos, ta_fee hadd, ?_⟩
      · simp [liqTrail, liqArrState, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, Pure.pure, *]
      rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      all_goals
        first
        | svm_symexec h
          iterate 3 skipStep h
          svm_symexec h
        | skip
      all_goals
        rcases ifRun h with ⟨_, h⟩ | ⟨hz, -⟩
        · rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
          case' inl => skipStep h
          all_goals
            rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
            case' inl => iterate 2 skipStep h
            all_goals
              iterate 4 skipStep h
              obtain ⟨_, hX⟩ := ta_runFee h
              exact Or.inr ⟨_, _, _, _, hX⟩
        · exact Or.inl (Percolator.Core.Kernels.Specs.u64_eq_zero_of_not_pos hz)
def resolvedPayout (market : Market) (leg : Leg) : Nat :=
  leg.posPnl.toNat * market.resolvedNum.toNat / market.resolvedDen.toNat
open Percolator.Core.Kernels.Specs (PFrame Ctx freeLegIfEmpty_spec u64_add_toNat u64_eq_zero_of_not_pos) in
/-- A successful claim (Op 17), chained from `input` and `s`: the leg `i` its `findLegLoop` selects on the resolved
market is flat. Under the account layout and 8 bytes of stack, `resolvedPayout` fits the market's realized pool,
the portfolio's capital at `post` (after the dust sweep) is its entry capital plus that payout, and the claimed
leg's `posPnl` and `resolvedPayout` at `post` are both `0` (post-state of this run only). -/
theorem handleClaimResolved_spec {input : Ptr} {s post : SvmState} (h : handleClaimResolved input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState) (i : UInt64),
    DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
    findLegLoop pfl.dataPtr (Market.read parsed mkt.dataPtr).marketId 0 parsed = .ok i parsed ∧ i.toNat < 8 ∧
    (Market.read parsed mkt.dataPtr).status = STATUS_RESOLVED ∧ (legAt parsed pfl.dataPtr i).side = SIDE_FLAT ∧
    (legAt parsed pfl.dataPtr i).rawBasis = 0 ∧ (PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr → StackRoom parsed 8 →
      resolvedPayout (Market.read parsed mkt.dataPtr) (legAt parsed pfl.dataPtr i) ≤
        (Market.read parsed mkt.dataPtr).realizedPool.toNat ∧
      (PortfolioHeader.read post pfl.dataPtr).capital.toNat = (PortfolioHeader.read parsed pfl.dataPtr).capital.toNat +
        resolvedPayout (Market.read parsed mkt.dataPtr) (legAt parsed pfl.dataPtr i) ∧
      (legAt post pfl.dataPtr i).posPnl = 0 ∧
      resolvedPayout (Market.read post mkt.dataPtr) (legAt post pfl.dataPtr i) = 0) := by
  have hDef : handleClaimResolved input s =
      (do
        let (dex, mkt, pfl, ix, progId) ← LeanSVM.Verify.unpack3 input PErr.aliasedAccounts
        Core.Impl.claimPayoutHandler.run (SolanaM.pure 0) ⟨LeanSVM.Verify.DslEvent.slot3 dex mkt pfl, ix, progId⟩
        let mid ← Market.get_marketId (AccountView.dataPtr mkt)
        let slotIdx ← findLegLoop (AccountView.dataPtr pfl) mid 0
        freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt)) s := rfl
  rw [hDef] at h
  peel h with ⟨dex, mkt, pfl, slice, pid⟩ parsed hParse
  peel h with _ sMid hPayout
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRes,
    slotIdx, _, _, hi, hFind, _, hSide, hRaw, _⟩ :=
    ClaimResolvedDslSpec.claimPayout_run_backward hPayout
  refine ⟨dex, mkt, pfl, slice, pid, parsed, slotIdx, by simpa [DexMarketPortfolioAccs.unpack] using hParse,
    hFind, hi, hRes, hSide, hRaw, fun pf room => ?_⟩
  obtain ⟨slotIdx', pay, _, hFind', hp, hPayR, _, hCapP, _, _, c, hFind2⟩ :=
    ClaimResolvedDslSpec.claimPayout_ctx hPayout pf room
  have hIdxEq : slotIdx' = slotIdx := (SvmStep.ok.inj (hFind'.symm.trans hFind)).1
  subst slotIdx'
  peel h with mid2 sMid2 hMid2
  simp only [Market.get_marketId, loadU64, rawLoadU64, SvmStep.ok.injEq] at hMid2
  rcases hMid2 with ⟨hMidEq, hSM2⟩
  rw [← hSM2] at h
  have hMidSame : mid2 = (Market.read parsed mkt.dataPtr).marketId := by
    rw [← hMidEq]
    exact congrArg Market.marketId c.rm
  rw [hMidSame] at h
  peel h with slotIdx2 sFind2 hF2
  have hF2Eq := hF2.symm.trans hFind2
  obtain ⟨hIdx2, hSF2⟩ := SvmStep.ok.inj hF2Eq
  rw [hIdx2, hSF2] at h
  peel h with _ sFree hFree
  obtain ⟨hSwH, hSwL⟩ := sweepResolvedDust_preserves_pfl pf h
  obtain ⟨-, hClr, hKeep, -, hFrH, -⟩ := freeLegIfEmpty_spec pf _ hi _ _ hFree
  have hPos : (legAt post pfl.dataPtr slotIdx).posPnl = 0 := by
    change (Leg.read post (legPtrAt pfl.dataPtr slotIdx)).posPnl = 0
    rw [hSwL slotIdx hi]
    exact if he : _ then (hClr he).symm ▸ rfl else (hKeep he).symm ▸ c.rl.symm ▸ rfl
  have hResPay : resolvedPayout (Market.read parsed mkt.dataPtr) (legAt parsed pfl.dataPtr slotIdx) = pay.toNat := by
    unfold resolvedPayout
    rw [hp]
    split
    · rename_i h0
      simp [h0]
    · rfl
  rw [hSwH, hFrH, c.rh, hResPay]
  exact ⟨UInt64.le_iff_toNat_le.mp hPayR, u64_add_toNat hCapP, hPos, by simp [resolvedPayout, hPos]⟩
/-- The selected slot and the clock sample are shared by both successful
refresh branches. A normal refresh may subsequently free the slot. -/
theorem handleRefreshLeg_spec {input : Ptr} {s post : SvmState} (h : handleRefreshLeg input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (parsed clockPre clockPost afterFind : SvmState) (slot i : UInt64) (flag : UInt8),
    DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
    Percolator.Core.Kernels.getClockSlot clockPre = .ok slot clockPost ∧ i.toNat < 8 ∧
    flag = (if slice.len ≥ 2 then afterFind.readU8 (slice.ptr + 1) else 0) ∧ ((flag = 2 ∧ ∃ probePre marked : SvmState,
    Leg.set_bankruptMark (legPtrAt (AccountView.dataPtr pfl) i) 1 probePre = .ok () marked ∧
    Leg.set_lastRefreshSlot (legPtrAt (AccountView.dataPtr pfl) i) slot marked = .ok () post) ∨
    (flag = 0 ∧ ∃ shortfall : UInt64, ∃ settled : SvmState,
    settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr pfl) i slot false afterFind = .ok shortfall settled ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i settled = .ok () post)) := by
  unfold handleRefreshLeg at h
  peel h with ⟨dex, mkt, pfl, slice, pid⟩ parsed hParse
  iterate 3 skipStep h
  svm_symexec h
  peel h with slot clockPost hClock
  svm_symexec h using [findLeg_readOnly]
  svm_symexec +split h 2
  all_goals
    refine ⟨dex, mkt, pfl, slice, pid, parsed, _, clockPost, clockPost₁, slot, _, _, hParse, hClock,
      UInt64.lt_iff_toNat_lt.mp hreq_1, by first | exact (ite_eq_left hc).symm | exact (ite_eq_right hc).symm, ?_⟩
    rcases ifRun h with ⟨probe, h⟩ | ⟨_, h⟩
    · refine Or.inl ⟨beq_iff_eq.mp probe, ?_⟩
      iterate 3 skipStep h
      obtain ⟨_, _, _, h⟩ := KernelSpecs.do_if_val_jp_ok h
      iterate 9 skipStep h
      exact ((bind_ok_iff _ _ _ _ _).mp h).elim fun _ ⟨m, h1, h2⟩ => ⟨_, m, h1, h2⟩
    · obtain ⟨zero, h⟩ := bind_require_ok h
      exact Or.inr ⟨beq_iff_eq.mp zero, (bind_ok_iff _ _ _ _ _).mp h⟩
/-- Typed record readback and array frame for the two stores of a bankruptcy probe. The frame hypotheses describe the
account layout, independently of the probe's arithmetic checks. -/
theorem bankruptProbe_readback {d f i slot : Ptr} {pre marked post : SvmState}
    (hf : SpanValid f portfolioLayout.totalSize) (hd : SpanValid d Dex.size)
    (hdf : spansDisjoint d Dex.size f portfolioLayout.totalSize) (hi : i.toNat < 8)
    (hMark : Leg.set_bankruptMark (legPtrAt f i) 1 pre = .ok () marked)
    (hStamp : Leg.set_lastRefreshSlot (legPtrAt f i) slot marked = .ok () post) :
    legAt post f i = { legAt pre f i with bankruptMark := 1, lastRefreshSlot := slot } ∧
    PortfolioHeader.read post f = PortfolioHeader.read pre f ∧ Dex.read post d = Dex.read pre d ∧
    ∀ j : UInt64, j.toNat < 8 → j ≠ i → legAt post f j = legAt pre f j := by
  have hArray := portfolioLayout.frame_of_spanValid hf
  have hv : SpanValid (legPtrAt f i) Leg.size := portfolioLayout.slot_spanValid hArray hi
  have mark := Leg.set_bankruptMark_memStackOr_struct _ _ _ _ hv hMark
  have stamp := Leg.set_lastRefreshSlot_memStackOr_struct _ _ _ _ hv hStamp
  have writes := mark.trans_same stamp
  refine ⟨?_, portfolioLayout.header_read_after_slot_memStackOr hArray hi writes,
    Dex.read_eq_of_memStackOr hd writes (fun _ hx hw => not_inSpan_of_spansDisjoint hdf
      (Specs.legLayout.elemSpan_sub_totalSpan hf hi ((Specs.legLayout_ptr f i).symm ▸ hw)) hx), fun j hj hne => ?_⟩
  · change Leg.read post (legPtrAt f i) =
      { Leg.read pre (legPtrAt f i) with bankruptMark := 1, lastRefreshSlot := slot }
    svm_field_eq
  · exact Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid hArray hj) writes
      (fun _ => not_inSpan_of_spansDisjoint (portfolioLayout.slot_disj_other hArray hi hj hne.symm))
private theorem packedMask (size tag : UInt64) (ht : tag &&& 3 = tag) : (((size <<< 8) ||| tag) &&& 3) = tag := by
  have h3 (x : UInt64) : (x &&& 3).toNat = x.toNat % 2 ^ 2 := by
    rw [UInt64.toNat_and, show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  apply UInt64.toNat_inj.mp
  rw [h3, UInt64.toNat_or, Nat.or_mod_two_pow, ← h3 tag, ht, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (8 : UInt64).toNat % 64 = 8 from rfl, show size.toNat * 2 ^ 8 % 2 ^ 64 % 2 ^ 2 = 0 by omega, Nat.zero_or]
/-- The two account counts used by this handler have the same executable CPI body as the TypedCpiExt wrapper. The
wrapper's additional count guard reduces to true in both cases. -/
theorem matcherCpi_single {prog ctx req : Ptr} {size : UInt64} : cpiCallMatcher prog ctx 0 0 req ((size <<< 8) ||| 1) =
    callExternalSigned1 prog ⟨req, ((size <<< 8) ||| 1) >>> 8⟩ ctx 1 := by
  unfold cpiCallMatcher callExternalSigned1 callExternalSigned
  simp (config := { decide := true }) only [packedMask size 1 (by decide), ↓reduceIte, beq_self_eq_true, Bool.true_or,
    show SolanaM.require true Err.invalidInstructionData = pure () by rfl, pure_bind]
theorem matcherCpi_three {prog ctx extra lp req : Ptr} {size : UInt64} :
    cpiCallMatcher prog ctx extra lp req ((size <<< 8) ||| 3) =
    callExternalSigned3 prog ⟨req, ((size <<< 8) ||| 3) >>> 8⟩ ctx 1 extra 0 lp 0 := by
  unfold cpiCallMatcher callExternalSigned3 callExternalSigned
  simp (config := { decide := true }) only [packedMask size 3 (by decide), ↓reduceIte, beq_self_eq_true, Bool.or_true,
    show SolanaM.require true Err.invalidInstructionData = pure () by rfl, pure_bind, bind_assoc]
section MatcherCpiFrame
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
  (b : TxSlotBundle c metas signers ix progId n)
/-- Every canonical account other than the context keeps its account data across the one-account matcher call. The frame
applies to any CPI handler, including one governed by `CpiPolicyAgave`. -/
theorem matcherCpi_single_preserves {ctx : Fin n} {callee request size : Ptr} {pre post : SvmState} {dirty : List Nat}
    (hCtx : b.nonDup ctx = true) (hPre : MemStackOr b.sPre pre (b.inDirtySlots dirty))
    (hHeader : AccMemUnchanged b.sPre pre (b.slotPtr ctx.val) 88) (room : StackRoom pre 257)
    (h : cpiCallMatcher callee (b.slotPtr ctx.val) 0 0 request ((size <<< 8) ||| 1) pre = .ok () post) :
    ∀ j : Fin n, b.nonDup j = true → j ≠ ctx →
    AccMemUnchanged pre post (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := fun j hNd hNe =>
  ((b.callExternalSigned1_bundle_preserves_other_slots hCtx hPre hHeader room.1 room.2
    (matcherCpi_single ▸ h)).2.2.2.2.2.2 j hNd (by simpa using fun he => hNe (Fin.ext he))).2
/-- The same isolation holds with the extra account and the LP portfolio passed
read-only. The quantified slots include the DEX, both portfolios and the markets. -/
theorem matcherCpi_three_preserves {ctx extra lp : Fin n} {callee request size : Ptr}
    {pre post : SvmState} {dirty : List Nat}
    (hCtx : b.nonDup ctx = true) (hExtra : b.nonDup extra = true) (hLp : b.nonDup lp = true)
    (hPre : MemStackOr b.sPre pre (b.inDirtySlots dirty)) (hHeader : AccMemUnchanged b.sPre pre (b.slotPtr ctx.val) 88)
    (hExtraHeader : AccMemUnchanged b.sPre pre (b.slotPtr extra.val) 88)
    (hLpHeader : AccMemUnchanged b.sPre pre (b.slotPtr lp.val) 88) (room : StackRoom pre 257)
    (h : cpiCallMatcher callee (b.slotPtr ctx.val) (b.slotPtr extra.val) (b.slotPtr lp.val)
    request ((size <<< 8) ||| 3) pre = .ok () post) : ∀ j : Fin n, b.nonDup j = true → j ≠ ctx →
    AccMemUnchanged pre post (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := fun j hNd hNe =>
  ((b.callExternalSigned3_bundle_preserves_other_slots hCtx hExtra hLp hPre hHeader hExtraHeader hLpHeader room.1
    room.2 (matcherCpi_three ▸ h)).2.2.2.2.2.2 j hNd (by simpa using fun he => hNe (Fin.ext he))).2
end MatcherCpiFrame
/-- Successful clearing runs the declarative close handler, resyncs leg margins, and frees the slot if empty. -/
theorem handleClearDeadLeg_spec {input : Ptr} {s post : SvmState} (h : handleClearDeadLeg input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (parsed beforeClose afterClose synced : SvmState)
    (i slot : UInt64) (status : UInt8),
    DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
    i.toNat < 8 ∧ (status = STATUS_ACTIVE ∨ status = STATUS_WINDDOWN) ∧
    Percolator.Core.Impl.clearDeadLegCloseHandler.run (pure status.toUInt64)
      ⟨LeanSVM.Verify.DslEvent.slot2 mkt pfl, slice, pid⟩ beforeClose = .ok () afterClose ∧
    syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) i slot afterClose = .ok () synced ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i synced = .ok () post := by
  unfold handleClearDeadLeg at h
  peel h with ⟨dex, mkt, pfl, slice, pid⟩ parsed hParse
  iterate 3 skipStep h
  svm_symexec h
  peel h with slot clockPost hClock
  svm_symexec h using [findLeg_readOnly]
  peel h with sf settled hSettle
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl =>
    iterate 3 skipStep h
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    all_goals iterate 8 skipStep h
  all_goals
    peel h with _ afterClose hClose
    peel h with _ synced hSync
    exact ⟨dex, mkt, pfl, slice, pid, parsed, _, afterClose, synced, _, slot, _,
      hParse, UInt64.lt_iff_toNat_lt.mp hreq_1, hreq, hClose, hSync, h⟩
/-! Compiled kit of the netted trade (mode 4): the hand-off IM check of `tradeCore`, the IM inequality and the
steps that keep it, the quantities and close phase of `tradeNettedCore`, and the staging block of `handleTrade`. -/
open Percolator.Core.Kernels.Specs (legLayout legLayout_ptr release_effect)
/-- A hand-off execution (mode 2 or 3) runs the IM check of the receiving portfolio `short` after crediting its
leg. From there it runs at most the IM check of `long` (if `long` paid a spread) and frees `long`'s slot `i`. -/
theorem tradeCore_handOffImCheck {dex market long short args : Ptr} {s post : SvmState}
    (mode : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore dex market long short args s = .ok () post) :
    ∃ (context slot i : UInt64) (before after freed : SvmState), i.toNat < 8 ∧
    requirePortfolioIm short context slot before = .ok () after ∧
    (freed = after ∨ requirePortfolioIm long context slot after = .ok () freed) ∧
    freeLegIfEmpty long i freed = .ok () post := by
  unfold tradeCore at h
  svm_symexec h
  skipStep h
  svm_symexec h
  rcases mode with m | m
  all_goals
    simp (config := { decide := true }) only [m, ↓reduceIte, Bool.or_true, Bool.true_or, beq_self_eq_true] at h
    svm_symexec h
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    svm_symexec h using [checkOracleFresh]
    obtain ⟨i, _, _, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    iterate 4
      svm_symexec h
      skipStep h
    rcases ifRun h with ⟨hRem, h⟩ | ⟨_, h⟩
  all_goals
    try
      have := hRem
      skipStep h
    iterate 3
      svm_symexec h
      skipStep h
    rcases ifRun h with ⟨hFee, h⟩ | ⟨_, h⟩
  all_goals
    try
      have := hFee
      svm_symexec h
      iterate 2 skipStep h
    skipStep h
    peel h with ⟨⟩ after hIm
    rcases ifRun h with ⟨hPaid, h⟩ | ⟨_, h⟩
  all_goals
    try
      have := hPaid
      rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals first
    | exact ⟨_, _, i, _, after, after, UInt64.lt_iff_toNat_lt.mp ‹i < MAX_LEGS›, hIm, Or.inl rfl, h⟩
    | exact ((bind_ok_iff ..).mp h).elim fun _ ⟨freed, hLong, hFree⟩ =>
        ⟨_, _, i, _, after, freed, UInt64.lt_iff_toNat_lt.mp ‹i < MAX_LEGS›, hIm, Or.inr hLong, hFree⟩
/-- The inequality `requirePortfolioIm` enforces: initial margin covered by free capital plus locked margin. -/
def ImOk (s : SvmState) (p : Ptr) : Prop := (PortfolioHeader.read s p).totalIm.toNat ≤
  (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat
/-- ASSUMED layout of the two portfolio accounts of a trade: valid and disjoint account data. -/
structure Pair (a b : Ptr) : Prop where
  va : SpanValid a PflOff.size
  vb : SpanValid b PflOff.size
  disj : spansDisjoint a PflOff.size b PflOff.size
theorem Pair.symm {a b : Ptr} (pr : Pair a b) : Pair b a := ⟨pr.vb, pr.va, spansDisjoint_symm pr.disj⟩
theorem Pair.hdr {a b : Ptr} (pr : Pair a b) : SpanValid b PortfolioHeader.size := legLayout.hdrSpan_valid pr.vb
/-- **Compiled (`requirePortfolioIm`).** The check of `a` is read-only on account data: it writes only stack
    scratch, so with its 320 bytes of stack the inequality of `b` survives it. -/
theorem im_after_check {a b ctx slot : Ptr} {s t : SvmState} (pr : Pair a b)
    (h : requirePortfolioIm a ctx slot s = .ok () t) (room : StackRoom s 320) (im : ImOk s b) : ImOk t b := by
  unfold ImOk
  rw [requirePortfolioIm_keeps (portfolioLayout.frame_of_spanValid pr.va) pr.hdr room h]
  exact im
/-- **Compiled (`freeLegIfEmpty`).** Freeing a slot of `a` writes inside that slot, so `b`'s inequality survives. -/
theorem im_after_free {a b i : Ptr} {s t : SvmState} (pr : Pair a b) (hi : i.toNat < 8)
    (h : freeLegIfEmpty a i s = .ok () t) (im : ImOk s b) : ImOk t b := by
  have vl : SpanValid (legPtrAt a i) Leg.size := legLayout_ptr a i ▸ legLayout.elemSpan_valid pr.va hi
  have d : (legLayout.totalSpan a).Disjoint (legLayout.totalSpan b) := pr.disj
  have d := legLayout.hdrSpan_within_totalSpan.disjoint ((legLayout.elemSpan_within_totalSpan pr.va hi).disjoint d).symm
  unfold ImOk
  rw [PortfolioHeader.read_eq_of_mem_agree pr.hdr fun x hx =>
    ((release_effect vl h).memory x (legLayout_ptr a i ▸ d.symm.not_mem hx)).symm]
  exact im
/-- Quantity closed bilaterally: `min qty (min closeB closeS)`, as `tradeNettedCore` computes it. -/
def nettedBoth (qty closeB closeS : UInt64) : UInt64 :=
  if qty < (if closeB < closeS then closeB else closeS) then qty else if closeB < closeS then closeB else closeS
/-- Quantity handed off after the close: against the seller's long if it has one, else the buyer's short. -/
def nettedHandOff (rem remS remB : UInt64) : UInt64 :=
  if remS > 0 then (if rem < remS then rem else remS) else if remB > 0 then (if rem < remB then rem else remB) else 0
/-- The close phase of `tradeNettedCore`, transcribed from the source: stage the sub-argument block, then run the
    mode-1 `tradeCore` when `both > 0`. Used only to pin the state `netted` in which the handler probes again. -/
def nettedClose (d m buyer seller args : Ptr) (both : UInt64) (s : SvmState) : SolanaM Unit := do
  let sub ← stackAlloc TradeArgs.size
  TradeArgs.set_mktKey sub (s.readU64 (args + TradeArgs.mktKeyOff))
  TradeArgs.set_execPrice sub (s.readU64 (args + TradeArgs.execPriceOff))
  TradeArgs.set_freshCtx sub (s.readU64 (args + TradeArgs.freshCtxOff))
  if both > 0 then
    TradeArgs.set_mode sub 1
    TradeArgs.set_allowWideClose sub (s.readU8 (args + TradeArgs.allowWideCloseOff))
    TradeArgs.set_qty sub both
    tradeCore d m seller buyer sub
/-- The staging block of `handleTrade`, transcribed from the source: the trailing-account cursor, the market
    array, the freshness context and the 40-byte argument block it returns. -/
def tradeStage (input : Ptr) (mkt pflS : AccountView) (pid : Ptr) (mode : UInt8) (qty price : UInt64) :
    SolanaM Ptr := do
  let nAccs ← numAccounts input
  let trailCnt := if nAccs > 6 then nAccs - 6 else 0
  let trailStart ← if trailCnt > 0 then do
      let ownerSRaw ← AccountView.nextCursor pflS
      AccountView.nextCursor ownerSRaw
    else pure 0
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pid
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart
  storeU64 freshCtx 32 trailCnt
  let args ← stackAlloc 40
  storeU64 args 0 (AccountView.keyPtr mkt)
  storeU64 args 8 mode.toUInt64
  storeU8 args 9 1
  storeU64 args 16 qty
  storeU64 args 24 price
  storeU64 args 32 freshCtx
  pure args
/-- **Compiled (`tradeStage`).** The staged block carries the quantity it was given. -/
theorem tradeStage_qty {input pid args : Ptr} {mkt pflS : AccountView} {mode : UInt8} {qty price : UInt64}
    {s entry : SvmState} (h : tradeStage input mkt pflS pid mode qty price s = .ok args entry) :
    entry.readU64 (args + TradeArgs.qtyOff) = qty := by
  have keep (w : SvmState) (a k v : UInt64) (hk : k = 24 ∨ k = 32) :
      (w.writeU64 (a + k) v).readU64 (a + 16) = w.readU64 (a + 16) := by
    rcases hk with rfl | rfl
    all_goals simp [SvmState.readU64, SvmState.readU32, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
      SvmState.writeU8, UInt64.add_assoc]
  unfold tradeStage at h
  skipStep h
  rcases ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  case' inl => skipStep h
  all_goals
    iterate 13 skipStep h
    svm_symexec h
    subst_vars
    exact (keep _ _ _ _ (.inr rfl)).trans ((keep _ _ _ _ (.inl rfl)).trans (SvmState.readU64_writeU64_same ..))
/-! The matcher settlement trace and the Op 23 (`TradeWithMatcher`) authorization specs. -/
/-- Each actual iteration validates its quote before entering either trade core.
The trace retains both the quote state and the core entry and exit states. -/
inductive MatcherSettlement (dex taker lp ctx : Ptr) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      (i.toNat ≥ 8 ∨ s.readU64 (ctx + 24) ≤ i) → MatcherSettlement dex taker lp ctx i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8}
      {long short : Ptr} :
      i.toNat < 8 → i < s.readU64 (ctx + 24) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty → (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost)) →
      MatcherSettlement dex taker lp ctx (i + 1) corePost post → MatcherSettlement dex taker lp ctx i s post
theorem settleMatcherOffersLoop_spec {dex taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : settleMatcherOffersLoop dex taker lp ctx i s = .ok () post) : MatcherSettlement dex taker lp ctx i s post := by
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi ih =>
    rw [settleMatcherOffersLoop, dite_eq_left hi] at h
    svm_symexec +split h
    · peel h with quote quotePost hQuote
      rcases quote with ⟨price, qty⟩
      obtain ⟨-, -, v1, v2, v3, v4, v5, v6, -⟩ := matcherLeg_valid hQuote
      svm_symexec +split h
      all_goals
        peel h with ⟨⟩ corePost hTrade
        exact MatcherSettlement.leg (UInt64.lt_iff_toNat_lt.mp hi) hc hQuote v1 v2 v3 v4 v5 v6
          (by first | exact Or.inl ⟨hc_1, hTrade⟩ | exact Or.inr ⟨hc_1, hTrade⟩) (ih h)
    · subst hpost
      exact MatcherSettlement.done (Or.inr (UInt64.not_lt.mp hc))
  | case2 i hi =>
    rw [settleMatcherOffersLoop, dite_eq_right hi] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact MatcherSettlement.done (Or.inl (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi)))
/-- Successful matching gives a CPI result at which the returned header is
valid and from which the actual settlement loop is reached. -/
theorem handleTradeWithMatcher_spec {input : Ptr} {s post : SvmState}
    (h : handleTradeWithMatcher input s = .ok () post) : ∃ (dex taker lp prog ctx : AccountView) (k seq : UInt64)
    (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧
    ((∃ extra : AccountView, cpiCallMatcher prog ctx extra lp request
    (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨ cpiCallMatcher prog ctx 0 0 request
    (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).magic = MAGIC_MRET ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).status = 0 ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).seq = seq ∧
    MatcherSettlement (AccountView.dataPtr dex) (AccountView.dataPtr taker)
    (AccountView.dataPtr lp) args 0 settlePre post := by
  unfold handleTradeWithMatcher at h
  peel h with ⟨n, first, slice, pid⟩ parsePre hParse
  iterate 2 skipStep h
  obtain ⟨hK, h⟩ := bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hK
  iterate 2 skipStep h
  peel h with ⟨dex, taker, owner, lp, prog, ctx, otherIx, otherProg⟩ parsed hAccounts
  repeat skipStep h
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl => iterate 2 skipStep h
  all_goals
    peel h with called afterCpi hCpi
    peel h with validated headerState hHeader
    have hHeaderFields := matcherHeader_valid hHeader
    iterate 13 skipStep h
    exact ⟨_, _, _, _, _, _, _, _, _, _, afterCpi, _, hK.1, hK.2, by first | exact Or.inl ⟨_, hCpi⟩ | exact Or.inr hCpi,
      hHeaderFields.1, hHeaderFields.2.1, hHeaderFields.2.2.1, settleMatcherOffersLoop_spec h⟩
private theorem tradePkzRule {β : Type} {p : Ptr} {f : Bool → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.Kernels.pubkeyIsZero p >>= f) s = .ok r s') :
    f (decide (readPubkey s p = Pubkey.zero)) s = .ok r s' :=
  PeelFrameAuto.bind_pubkeyIsZero_ok h
private theorem tb_some {c : Chain} {key : Pubkey} {P : ChainAcct → Prop} (h : P (c.acctOrEmpty key))
    (h0 : c.accts key = none → ¬ P (c.acctOrEmpty key)) : ∃ a, c.accts key = some a ∧ P a :=
  match hc : c.accts key with
  | none => absurd h (h0 hc)
  | some a => ⟨a, rfl, by rwa [Chain.acctOrEmpty, hc] at h⟩
/- The serialized signer, ownership and CPI-target facts shared by both entry points. -/
set_option quotPrecheck false in
set_option hygiene false in
local notation "MatcherAuthorization(" c "," metas "," signers "," txIx "," txProg "," hCpi ")" =>
    ∃ b : TxSlotBundle c metas signers txIx txProg 6, (∀ i, b.nonDup i = true) ∧
      ValidSerializedInput (b.sPreCpi hCpi) ACC_MEM_LO b.specs (UInt64.ofNat (txIx).size) ∧
      (b.sPreCpi hCpi).readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 ∧ b.key 2 ∈ signers ∧
      (∃ a, (c).accts (b.key 1) = some a ∧ a.owner = txProg ∧ (PortfolioHeader.readBytes a.data).owner = b.key 2) ∧
      (∃ a, (c).accts (b.key 3) = some a ∧ a.owner = txProg ∧ (PortfolioHeader.readBytes a.data).matcherCtx = b.key 5 ∧
        (PortfolioHeader.readBytes a.data).matcherCtx ≠ Pubkey.zero) ∧
      (∃ a, (c).accts (b.key 4) = some a ∧ a.executable = true) ∧ b.key 4 ≠ txProg ∧
      (∃ a, (c).accts (b.key 5) = some a ∧ a.owner = b.key 4) ∧
      ∃ (k : UInt64) (request : Ptr) (beforeCpi afterCpi : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧
        ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) request
          (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi =
          .ok () afterCpi)
/-- **Op 23 (`TradeWithMatcher`) serialized-transaction authorization.** A successful compiled
`handleTradeWithMatcher` on the serialized transaction (`ValidSerializedInput`) forces five facts.
The taker authority slot is a transaction signer. The taker portfolio is program-owned with `owner` equal to
that slot's key. The LP portfolio is program-owned with a non-zero `matcherCtx` equal to the context slot's key.
The matcher program slot is an executable account distinct from this program, and the context account is owned
by it. The CPI targets exactly those serialized slots. -/
theorem handleTradeWithMatcher_auth_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {txIx : ByteArray} {txProg : Pubkey}
    (hB : AgaveTxBounds c metas signers txIx) (hCpi : VerifyCpiHandler) {post : SvmState}
    (h : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers txIx txProg hCpi) = .ok () post) :
    MatcherAuthorization(c, metas, signers, txIx, txProg, hCpi) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers txIx txProg hCpi hB
  unfold handleTradeWithMatcher at h
  svm_symexec h using [TradeWithMatcherPrefixAccs.unpack, @LeanSVM.Verify.unpack6, tradePkzRule]
  rcases a with ⟨a0, a1, a2, a3, a4, a5, ixP, pidP⟩
  obtain ⟨⟨⟩, -⟩ := (pure_ok_iff ..).mp hmatch_1
  obtain ⟨-, hL, rfl, rfl, rfl, rfl, rfl, rfl, -, -, m0, m1, m2, m3, m4, m5⟩ := hv.parseStrict6_ok hparse_1
  let b : TxSlotBundle c metas signers txIx txProg 6 := mkStrictBundle hB (txAccSpecs_length .. ▸ hL) fun i => by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    all_goals first | assumption | omega
  have nd : ∀ i, b.nonDup i = true := fun _ => rfl
  cases hv.parseIxOnly_valid.symm.trans hparse
  have hOwnP : readPubkey (b.sPreCpi hCpi) b.progIdPtr = txProg := (b.sPreCpi_readPubkey hCpi _).trans b.lift_progId
  have hKey (i : Fin 6) : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    (b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr (nd i))
  have hPfl (i : Fin 6) (hO : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) = readPubkey (b.sPreCpi hCpi) b.progIdPtr)
      (hLn : (b.sPreCpi hCpi).readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = PflOff.size)
      (hMg : (b.sPreCpi hCpi).readU32 (b.dataPtr i.val) = MAGIC_PORTFOLIO) : ∃ a, c.accts (b.key i) = some a ∧
      a.owner = txProg ∧ PortfolioHeader.readBytes a.data = PortfolioHeader.read b.sPre (b.dataPtr i.val) := by
    obtain ⟨a, ha, hao, has, -, -⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) (nd i)
      (by decide) (fun _ _ => rfl) (hO.trans hOwnP) hLn hMg
    have hAc : b.acct i = a := by rw [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
    have hPre := PortfolioHeader.readBytes_eq_read_pre b (nd i) (hAc ▸ Nat.le_trans (by decide) (Nat.le_of_eq has.symm))
    rw [hAc] at hPre
    exact ⟨a, ha, hao, hPre⟩
  obtain ⟨tA, htA, htO, htR⟩ := hPfl 1 howned_3 howned_1_1 howned_2_1
  obtain ⟨lA, hlA, hlO, hlR⟩ := hPfl 3 howned_4 howned_1_2 howned_2_2
  have hSz : 0 < (b.acct 5).data.size := Nat.pos_of_ne_zero fun h0 => by
    have h6 : _ ≤ UInt64.ofNat (b.acct 5).data.size :=
      ((b.sPreCpi_readU64 hCpi _).trans (b.slot_info (nd 5)).2.2.2.2.2.2.1) ▸ hreq_6
    rw [h0] at h6
    have : _ ≤ (8 : UInt64) := hreq_1.2
    u64_arith
  iterate 18 skipStep h
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl => iterate 2 skipStep h
  all_goals
    peel h with called afterCpi hCall
    exact
      ⟨b, nd, hv, hrequireSigner, (b.slot_info (nd 2)).2.2.2.2.2.2.2.1.mp hrequireSigner, ⟨tA, htA, htO, htR ▸
      (b.sPreCpi_readPubkey hCpi _).symm.trans (hkey_2.trans (hKey 2))⟩, ⟨lA, hlA, hlO, hlR ▸ (b.sPreCpi_readPubkey hCpi
      _).symm.trans (hkey_3.trans (hKey 5)), hlR ▸ fun hz => hreq_4 ((b.sPreCpi_readPubkey hCpi _).trans hz)⟩, tb_some
      (b.lift_checkExecutable (nd 4) (err := 0) (require_succeeds _ 0 _ (bne_iff_ne.mpr hreq_5))).1 (fun hc => by simp
      [Chain.acctOrEmpty, hc]), fun hEq => hkeyNe_1 ((hKey 4).trans (hEq.trans hOwnP.symm)), (tb_some (P := fun a => 0 <
      a.data.size ∧ a.owner = b.key 4) ⟨hSz, (b.slot_info (nd 5)).2.2.2.2.1.symm.trans (((b.sPreCpi_readPubkey hCpi
      _).symm.trans hkey_4).trans (hKey 4))⟩ fun hc => by simp [Chain.acctOrEmpty, hc]).imp fun _ h => ⟨h.1, h.2.2⟩, _,
      _, _, afterCpi, hreq_1.1, hreq_1.2, by first | exact Or.inl ⟨_, hCall⟩ | exact Or.inr hCall⟩
private theorem checkMatcher_auth_step (matcherProg matcherCtx : AccountView) (pid err : Ptr)
    (s s' : SvmState) (h : DslTrailAndMatcher.checkMatcher matcherProg matcherCtx pid err s = .ok () s') :
    SymFrame (fun _ => False) s s' ∧ StackStep s s' 0 ∧ s' = s ∧
      s.readU8 (matcherProg + ABI.accIsExecutableOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s pid ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) := by
  obtain ⟨rfl, h1, h2, h3⟩ := (DslTrailAndMatcher.checkMatcher_ok_iff matcherProg matcherCtx pid err s s').mp h
  exact ⟨⟨fun _ _ => rfl, Nat.le_refl _, rfl⟩, by simp [StackStep], rfl, h1, h2, h3⟩

/-- **Op 23 (`TradeWithMatcher`) serialized-transaction authorization on `#128` DSL `tradeWithMatcherEntry`.** -/
theorem tradeWithMatcherEntry_auth_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {txIx : ByteArray} {txProg : Pubkey}
    (hB : AgaveTxBounds c metas signers txIx) (hCpi : VerifyCpiHandler) {post : SvmState}
    (h : Percolator.Core.Impl.tradeWithMatcherEntry ACC_MEM_LO
      (serializeTxWithCpi c metas signers txIx txProg hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers txIx txProg 6, (∀ i, b.nonDup i = true) ∧
      ValidSerializedInput (b.sPreCpi hCpi) ACC_MEM_LO b.specs (UInt64.ofNat txIx.size) ∧
      (b.sPreCpi hCpi).readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 ∧ b.key 2 ∈ signers ∧
      (∃ a, c.accts (b.key 1) = some a ∧ a.owner = txProg ∧ (PortfolioHeader.readBytes a.data).owner = b.key 2) ∧
      (∃ a, c.accts (b.key 3) = some a ∧ a.owner = txProg ∧ (PortfolioHeader.readBytes a.data).matcherCtx = b.key 5 ∧
        (PortfolioHeader.readBytes a.data).matcherCtx ≠ Pubkey.zero) ∧
      (∃ a, c.accts (b.key 4) = some a ∧ a.executable = true) ∧ b.key 4 ≠ txProg ∧
      (∃ a, c.accts (b.key 5) = some a ∧ a.owner = b.key 4) ∧
      ∃ (k : UInt64) (request : Ptr) (beforeCpi afterCpi : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧
        ((∃ extra : AccountView, Percolator.Core.Impl.invokeMatcher3Dsl (b.slotPtr 4) (b.slotPtr 5) extra
            (b.slotPtr 3) request (32 + k * 48) beforeCpi = .ok () afterCpi) ∨
          Percolator.Core.Impl.invokeMatcher1Dsl (b.slotPtr 4) (b.slotPtr 5) request (32 + k * 48) beforeCpi =
            .ok () afterCpi) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers txIx txProg hCpi hB
  have hsp : (serializeTxWithCpi c metas signers txIx txProg hCpi).stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 ∧ 65536 ≤ STACK_MEM_HI.toNat := by
    decide
  rw [Percolator.Core.Impl.tradeWithMatcherEntry_eq] at h
  obtain ⟨hL, accs, hSlots, _, h⟩ :=
    DslTrailAndMatcher.withPrefixWithDup_ok (by decide) (fun _ => trivial) hv h
  obtain ⟨a0, n0⟩ := hSlots 0
  obtain ⟨a1, n1⟩ := hSlots 1
  obtain ⟨a2, n2⟩ := hSlots 2
  obtain ⟨a3, n3⟩ := hSlots 3
  obtain ⟨a4, n4⟩ := hSlots 4
  obtain ⟨a5, n5⟩ := hSlots 5
  let b : TxSlotBundle c metas signers txIx txProg 6 := mkStrictBundle hB (txAccSpecs_length .. ▸ hL) fun i => by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    all_goals first | assumption | omega
  have nd : ∀ i, b.nonDup i = true := fun _ => rfl
  unfold Percolator.Core.Impl.tradeWithMatcherBody at h
  simp only [a0, a1, a2, a3, a4, a5] at h
  svm_symexec h using [tradePkzRule, checkMatcher_auth_step]
  obtain ⟨_, _, hEq5, hMExec, hMNePid, hMCtxOwn⟩ := checkMatcher_auth_step _ _ _ _ _ _ hcheckMatcher
  have hSp3 : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  have hCtxGe : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  have ag4 (x : Ptr) (lo : ACC_MEM_LO.toNat ≤ x.toNat) : s₄.mem x = (b.sPreCpi hCpi).mem x := by
    have hF4 := SymFrame.of_eq_writeU64 hs₄
    have hOut : ¬ WSpan (ctxBuf + 40) 8 x := fun hy => by
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have := u64_add_toNat_noWrap (a := ctxBuf) (b := 40) (by omega)
      have := x.toNat_lt
      unfold WSpan at hy
      omega
    have h3 : s₃.mem x = (b.sPreCpi hCpi).mem x := by
      simp only [hs₁, hs₂, hs₃, withStackSp]
      rfl
    exact (hF4.mem x (fun h' => h'.elim (fun hlt => absurd hlt (by omega)) hOut)).trans h3
  have hOwnP4 : readPubkey s₄ b.progIdPtr = txProg := by
    have pidAt := CpiCallerFrame.afterAccsPtr_toNat hv
    have nwI := hv.noWrap
    have : (8 : UInt64).toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)) (b := 8) (by omega)
    have := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)
      (b := UInt64.ofNat txIx.size) (by omega)
    have hEq := readPubkey_eq_of_memEqRange
      (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat txIx.size)
      (s1 := s₄) (s2 := b.sPreCpi hCpi) (by omega) fun x hx => ag4 x (Nat.le_trans (by omega) hx.1)
    exact hEq.trans ((b.sPreCpi_readPubkey hCpi _).trans b.lift_progId)
  have hKey4 (i : Fin 6) : readPubkey s₄ (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
    have hi := b.slot_info (nd i)
    have : ABI.accKeyOffset.toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accKeyOffset) (by omega)
    have hEq := readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (b.slotPtr i.val)) (s1 := s₄)
      (s2 := b.sPreCpi hCpi) (by
        change (_ + ABI.accKeyOffset).toNat + 32 ≤ _
        omega) fun x hx => ag4 x (by
          have := hx.1
          change (_ + ABI.accKeyOffset).toNat ≤ _ at this
          omega)
    exact hEq.trans ((b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr (nd i)))
  have hSlotAg (i : Fin 6) : ∀ x, inSpanNat (b.slotPtr i.val) 92 x → s₄.mem x = b.sPre.mem x := fun x hx =>
    (ag4 x (Nat.le_trans (b.slot_info (nd i)).1 hx.1)).trans rfl
  have hPfl (i : Fin 6) (hO : accOwner s₄ (b.slotPtr i.val) = readPubkey s₄ b.progIdPtr)
      (hLn : s₄.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = PflOff.size)
      (hMg : s₄.readU32 (b.dataPtr i.val) = MAGIC_PORTFOLIO) : ∃ a, c.accts (b.key i) = some a ∧
      a.owner = txProg ∧ PortfolioHeader.readBytes a.data = PortfolioHeader.read b.sPre (b.dataPtr i.val) := by
    obtain ⟨a, ha, hao, has, -, -⟩ := b.unpack_owned_magic_slot_of_agree (s := s₄) (nd i)
      (by decide) (hSlotAg i) (hO.trans hOwnP4) hLn hMg
    have hAc : b.acct i = a := by rw [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
    have hPre := PortfolioHeader.readBytes_eq_read_pre b (nd i) (hAc ▸ Nat.le_trans (by decide) (Nat.le_of_eq has.symm))
    rw [hAc] at hPre
    exact ⟨a, ha, hao, hPre⟩
  obtain ⟨tA, htA, htO, htR⟩ := hPfl 1 howned_3 howned_1_1 howned_2_1
  obtain ⟨lA, hlA, hlO, hlR⟩ := hPfl 3 howned_4 howned_1_2 howned_2_2
  have hDataPk (i : Fin 6) (off : UInt64) (hFit : off.toNat + 32 ≤ PflOff.size.toNat)
      (hSzP : (b.acct i).data.size = PflOff.size.toNat) :
      readPubkey s₄ (b.dataPtr i.val + off) = readPubkey b.sPre (b.dataPtr i.val + off) := by
    have hi := b.slot_info (nd i)
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataOffset) (by omega)
    have hD : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
      change (b.slotPtr i.val + ABI.accDataOffset).toNat = _
      omega
    have := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := off) (by omega)
    exact readPubkey_eq_of_memEqRange (a := b.dataPtr i.val + off) (s1 := s₄) (s2 := b.sPre)
      (by omega) fun x hx => ag4 x (by
        have := hx.1
        omega)
  have hSz1 : (b.acct 1).data.size = PflOff.size.toNat := by
    obtain ⟨_, ha, _, has, -, -⟩ := b.unpack_owned_magic_slot_of_agree (s := s₄) (nd 1)
      (by decide) (hSlotAg 1) (howned_3.trans hOwnP4) howned_1_1 howned_2_1
    rw [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
    exact has
  have hSz3 : (b.acct 3).data.size = PflOff.size.toNat := by
    obtain ⟨_, ha, _, has, -, -⟩ := b.unpack_owned_magic_slot_of_agree (s := s₄) (nd 3)
      (by decide) (hSlotAg 3) (howned_4.trans hOwnP4) howned_1_2 howned_2_2
    rw [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
    exact has
  have hSig2 : (b.sPreCpi hCpi).readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 := by
    have hi2 := b.slot_info (nd 2)
    have : ABI.accIsSignerOffset.toNat = 1 := rfl
    have h2v : (2 : Fin 6).val = 2 := rfl
    rw [h2v] at hi2
    have := u64_add_toNat_noWrap (a := b.slotPtr 2) (b := ABI.accIsSignerOffset) (by omega)
    have hEq := ag4 (b.slotPtr 2 + ABI.accIsSignerOffset) (by omega)
    change (b.sPreCpi hCpi).mem (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0
    rw [← hEq]
    exact hrequireSigner
  have hExec4 : (b.sPreCpi hCpi).readU8 (b.slotPtr 4 + ABI.accIsExecutableOffset) ≠ 0 := by
    have hi4 := b.slot_info (nd 4)
    have : ABI.accIsExecutableOffset.toNat = 3 := rfl
    have h4v : (4 : Fin 6).val = 4 := rfl
    rw [h4v] at hi4
    have := u64_add_toNat_noWrap (a := b.slotPtr 4) (b := ABI.accIsExecutableOffset) (by omega)
    have hEq := ag4 (b.slotPtr 4 + ABI.accIsExecutableOffset) (by omega)
    change (b.sPreCpi hCpi).mem (b.slotPtr 4 + ABI.accIsExecutableOffset) ≠ 0
    rw [← hEq]
    exact hMExec
  have hOwn5 : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 5)) = b.key 4 := by
    have hi5 := b.slot_info (nd 5)
    have : ABI.accOwnerOffset.toNat = 40 := rfl
    have h5v : (5 : Fin 6).val = 5 := rfl
    rw [h5v] at hi5
    have := u64_add_toNat_noWrap (a := b.slotPtr 5) (b := ABI.accOwnerOffset) (by omega)
    have hEq := readPubkey_eq_of_memEqRange (a := AccountView.ownerPtr (b.slotPtr 5)) (s1 := s₄)
      (s2 := b.sPre) (by
        change (_ + ABI.accOwnerOffset).toNat + 32 ≤ _
        omega) fun x hx => ag4 x (by
          have := hx.1
          change (_ + ABI.accOwnerOffset).toNat ≤ _ at this
          omega)
    exact hEq.symm.trans (hMCtxOwn.trans (hKey4 4))
  have hSz : 0 < (b.acct 5).data.size := Nat.pos_of_ne_zero fun h0 => by
    have hi5 := b.slot_info (nd 5)
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    have h5v : (5 : Fin 6).val = 5 := rfl
    rw [h5v] at hi5
    have := u64_add_toNat_noWrap (a := b.slotPtr 5) (b := ABI.accDataLenOffset) (by omega)
    have hDL : s₄.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 5).data.size :=
      (readU64_eq_of_memEqRange (a := b.slotPtr 5 + ABI.accDataLenOffset) (s1 := s₄) (s2 := b.sPre)
        (by omega) fun x hx => ag4 x (by
          have := hx.1
          omega)).trans hi5.2.2.2.2.2.2.1
    change s₅.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) ≥ _ at hreq_5
    rw [hEq5, hDL, h0] at hreq_5
    have hle := UInt64.le_iff_toNat_le.mp hreq_5
    have hk8 : (s₄.readU64 (ctxBuf + 40)).toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat'] at hle
    simp only [UInt64.reduceToNat] at hle
    omega
  iterate 15 skipStep h
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · iterate 2 skipStep h
    peel h with called afterCpi hCall
    cases called
    have hCall' : Percolator.Core.Impl.invokeMatcher3Dsl (b.slotPtr 4) (b.slotPtr 5) _ (b.slotPtr 3) reqBuf
        (32 + s₄.readU64 (ctxBuf + 40) * 48) _ = .ok () afterCpi := hCall
    exact
      ⟨b, nd, hv, hSig2, (b.slot_info (nd 2)).2.2.2.2.2.2.2.1.mp hSig2,
        ⟨tA, htA, htO, htR ▸ (hDataPk 1 PortfolioHeader.ownerOff (by decide) hSz1).symm.trans (hkey_2.trans (hKey4 2))⟩,
        ⟨lA, hlA, hlO,
          hlR ▸ (hDataPk 3 PortfolioHeader.matcherCtxOff (by decide) hSz3).symm.trans (hkey_3.trans (hKey4 5)),
          hlR ▸ fun hz => hreq_4 ((hDataPk 3 PortfolioHeader.matcherCtxOff (by decide) hSz3).trans hz)⟩,
        tb_some (b.lift_checkExecutable (nd 4) (err := 0) (require_succeeds _ 0 _ (bne_iff_ne.mpr hExec4))).1
          (fun hc => by simp [Chain.acctOrEmpty, hc]),
        fun hEq => hMNePid ((hKey4 4).trans (hEq.trans hOwnP4.symm)),
        (tb_some (P := fun a => 0 < a.data.size ∧ a.owner = b.key 4)
          ⟨hSz, (b.slot_info (nd 5)).2.2.2.2.1.symm.trans hOwn5⟩
          fun hc => by simp [Chain.acctOrEmpty, hc]).imp fun _ h' => ⟨h'.1, h'.2.2⟩,
        s₄.readU64 (ctxBuf + 40), reqBuf, _, afterCpi, hreq_1.1, hreq_1.2, Or.inl ⟨_, hCall'⟩⟩
  · peel h with called afterCpi hCall
    cases called
    have hCall' : Percolator.Core.Impl.invokeMatcher1Dsl (b.slotPtr 4) (b.slotPtr 5) reqBuf
        (32 + s₄.readU64 (ctxBuf + 40) * 48) _ = .ok () afterCpi := hCall
    exact
      ⟨b, nd, hv, hSig2, (b.slot_info (nd 2)).2.2.2.2.2.2.2.1.mp hSig2,
        ⟨tA, htA, htO, htR ▸ (hDataPk 1 PortfolioHeader.ownerOff (by decide) hSz1).symm.trans (hkey_2.trans (hKey4 2))⟩,
        ⟨lA, hlA, hlO,
          hlR ▸ (hDataPk 3 PortfolioHeader.matcherCtxOff (by decide) hSz3).symm.trans (hkey_3.trans (hKey4 5)),
          hlR ▸ fun hz => hreq_4 ((hDataPk 3 PortfolioHeader.matcherCtxOff (by decide) hSz3).trans hz)⟩,
        tb_some (b.lift_checkExecutable (nd 4) (err := 0) (require_succeeds _ 0 _ (bne_iff_ne.mpr hExec4))).1
          (fun hc => by simp [Chain.acctOrEmpty, hc]),
        fun hEq => hMNePid ((hKey4 4).trans (hEq.trans hOwnP4.symm)),
        (tb_some (P := fun a => 0 < a.data.size ∧ a.owner = b.key 4)
          ⟨hSz, (b.slot_info (nd 5)).2.2.2.2.1.symm.trans hOwn5⟩
          fun hc => by simp [Chain.acctOrEmpty, hc]).imp fun _ h' => ⟨h'.1, h'.2.2⟩,
        s₄.readU64 (ctxBuf + 40), reqBuf, _, afterCpi, hreq_1.1, hreq_1.2, Or.inr hCall'⟩

/-- **`Core.dispatch` at `op = 23`.** The same authorization facts hold for the serialized-transaction run of
`Core.dispatch` whose instruction-data opcode byte is `IxOp.tradeWithMatcher`. -/
theorem dispatch_tradeWithMatcher_auth_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {txIx : ByteArray} {txProg : Pubkey} (hB : AgaveTxBounds c metas signers txIx) (hCpi : VerifyCpiHandler)
    {post : SvmState} {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hParse : parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers txIx txProg hCpi) =
      .ok (n, first, ix, pid) (serializeTxWithCpi c metas signers txIx txProg hCpi))
    (hOp : (serializeTxWithCpi c metas signers txIx txProg hCpi).readU8 ix.ptr = IxOp.tradeWithMatcher)
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers txIx txProg hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers txIx txProg 6, (∀ i, b.nonDup i = true) ∧
      ValidSerializedInput (b.sPreCpi hCpi) ACC_MEM_LO b.specs (UInt64.ofNat txIx.size) ∧
      (b.sPreCpi hCpi).readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 ∧ b.key 2 ∈ signers ∧
      (∃ a, c.accts (b.key 1) = some a ∧ a.owner = txProg ∧ (PortfolioHeader.readBytes a.data).owner = b.key 2) ∧
      (∃ a, c.accts (b.key 3) = some a ∧ a.owner = txProg ∧ (PortfolioHeader.readBytes a.data).matcherCtx = b.key 5 ∧
        (PortfolioHeader.readBytes a.data).matcherCtx ≠ Pubkey.zero) ∧
      (∃ a, c.accts (b.key 4) = some a ∧ a.executable = true) ∧ b.key 4 ≠ txProg ∧
      (∃ a, c.accts (b.key 5) = some a ∧ a.owner = b.key 4) ∧
      ∃ (k : UInt64) (request : Ptr) (beforeCpi afterCpi : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧
        ((∃ extra : AccountView, Percolator.Core.Impl.invokeMatcher3Dsl (b.slotPtr 4) (b.slotPtr 5) extra
            (b.slotPtr 3) request (32 + k * 48) beforeCpi = .ok () afterCpi) ∨
          Percolator.Core.Impl.invokeMatcher1Dsl (b.slotPtr 4) (b.slotPtr 5) request (32 + k * 48) beforeCpi =
            .ok () afterCpi) := by
  apply tradeWithMatcherEntry_auth_spec hB hCpi (post := post)
  unfold Percolator.Core.dispatch at h
  svm_symexec h
  cases hParse.symm.trans hparse
  simpa (config := { decide := true }) only [u64_add_0, hOp, ↓reduceIte] using h
end Percolator.Verify.AbstractTradeAndLiqSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeAndLiqSpecs."
