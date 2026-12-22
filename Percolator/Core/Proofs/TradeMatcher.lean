import Percolator.Core.Proofs.TradeAndLiqHelpers
import Percolator.Core.Proofs.TradeMatcherQuotes
import Percolator.Verify.PromiseCoreWaveHandlersTradeCore
import Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher

/-!
# Percolator.Core.Proofs.TradeMatcher

Kernel-pure universal backward and rejection proofs for Op 23
(`IxOp.tradeWithMatcher`, `Percolator.Core.Impl.tradeWithMatcherEntry`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep)
open LeanSVM.Verify.SymExec (SymFrame WSpan withStackSp)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.DslTrailAndMatcher
  (withPrefixWithDup_ok checkMatcher checkMatcher_ok_iff MatcherCpiSetup matcherInfos matcherMetas)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout legLayout_ptr
   findLegLoop_spec Wall FirstRes inFieldSpans_inSpan)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractSimpleSpecs (slotDirty)
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWaveHandlersTrade
open Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Core.Proofs.TradeHelpers
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot tradeCore_foot tradeNettedCore_foot mulDiv64CeilSat_foot TradeW SolventW
   prep_mkt ctx_cells cell_toNat wspan_range requirePortfolioIm_foot
   findOrAllocLegSlot_foot settleAndRefreshLeg_foot applyExecSpread_foot postAdlRawAddU64_foot
   deriveAdlU64_foot legCloseCap_foot computeMarginReq_foot creditTradeFee_foot updatePremiumEwma_foot
   creditLegRaw_foot debitLegRaw_foot sideCapAndRedU64_foot bilateralReduceCore_foot freeLegIfEmpty_foot)
open Percolator.Verify.PromiseCoreMatcherFootprints (prep_slots)
open Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher
  (quad CallW LoopW callW_spans tail_rel fullB offered
   prepOffersLoopDsl_eq validateMatcherHeaderDsl_eq settleOffersLoopDsl_eq
   invokeMatcher1Dsl_eq_dsl invokeMatcher3Dsl_eq_dsl invokeMatcher_bundle_frame)

private theorem twm_add_k_le {n k : UInt64} {L : Nat} (hn : n.toNat ≤ 7) (hk : k.toNat ≤ 8) (hL : L < 2 ^ 64)
    (h : n + k ≤ UInt64.ofNat L) : n.toNat + k.toNat ≤ L := by
  have h0 := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hL,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hn hk) (by decide))] at h0
  exact h0

private theorem checkMatcher_ok_core (matcherProg matcherCtx : AccountView) (pid err : Ptr)
    (s s' : SvmState) (h : checkMatcher matcherProg matcherCtx pid err s = .ok () s') :
    SymFrame (fun _ => False) s s' ∧ StackStep s s' 0 ∧ s' = s ∧
      s.readU8 (matcherProg + ABI.accIsExecutableOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s pid ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) := by
  obtain ⟨rfl, h1, h2, h3⟩ := (checkMatcher_ok_iff matcherProg matcherCtx pid err s s').mp h
  exact ⟨⟨fun _ _ => rfl, Nat.le_refl _, rfl⟩, by simp [StackStep], rfl, h1, h2, h3⟩

private theorem prep_mkt_dex {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen arr req k dexPtr pidPtr ixPtr : UInt64}
    (cur ctx i : UInt64) (s0 s t : SvmState) (r : Ptr) (hv : ValidSerializedInput s0 input specs ixLen)
    (ag : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (geo : ctx.toNat + 56 ≤ req.toNat ∧ req.toNat + 416 ≤ arr.toNat ∧ arr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (sp : s.stackSp.toNat ≤ ctx.toNat) (c0 : s.readU64 (ctx + 0) = dexPtr)
    (c8 : s.readU64 (ctx + 8) = pidPtr) (c16 : s.readU64 (ctx + 16) = ixPtr)
    (c24 : s.readU64 (ctx + 24) = arr)
    (c32 : s.readU64 (ctx + 32) = req) (c40 : s.readU64 (ctx + 40) = k)
    (hk : k ≤ MAX_LEGS) (hn : 6 + k.toNat ≤ specs.length)
    (hcur : cur = accPtr input specs (6 + i.toNat)) (hi : i ≤ k)
    (hDexNw : ACC_MEM_LO.toNat ≤ dexPtr.toNat ∧ dexPtr.toNat + 32 ≤ 2 ^ 64)
    (hIxNw : ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + 2 + 18 * k.toNat ≤ 2 ^ 64)
    (h : prepMatcherOffersLoop cur ctx i s = .ok r t) :
    ∀ j, i ≤ j → j < k →
      readPubkey s0 (AccountView.dataPtr (accPtr input specs (6 + j.toNat)) + Market.dexOff) =
        readPubkey s0 dexPtr ∧
      (s0.readU8 (ixPtr + (2 + j * 18)) = 0 ∨ s0.readU8 (ixPtr + (2 + j * 18)) = 1 ∨
        s0.readU8 (ixPtr + (2 + j * 18)) = 4) := by
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hk
  have ik := UInt64.le_iff_toNat_le.mp hi
  rw [prepMatcherOffersLoop] at h
  svm_symexec +split h using [isNonDupAcc]
  · have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
    have e := Percolator.Core.Kernels.Specs.succ_toNat i8
    have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 := by decide
    have lt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (c40 ▸ hc_1)
    rw [c0] at hkey
    rw [c24] at hs₁
    rw [c32] at hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉
    have m48 : (i * 48).toNat = i.toNat * 48 := by
      rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
    have t32 : (32 : UInt64).toNat = 32 := rfl
    have r32 := u64_add_toNat_noWrap (a := req) (b := 32) (by omega)
    have ri := u64_add_toNat_noWrap (a := req + 32) (b := i * 48) (by omega)
    have inreq (c : UInt64) (n : Nat) (x : Ptr) (cn : c.toNat + n ≤ 48)
        (hx : WSpan (req + 32 + i * 48 + c) n x) : req.toNat + 32 ≤ x.toNat ∧ x.toNat < req.toNat + 416 := by
      have e' := u64_add_toNat_noWrap (a := req + 32 + i * 48) (b := c) (by omega)
      have h' := wspan_range hx (by omega)
      exact ⟨by omega, by omega⟩
    have f19 : SymFrame (fun x => req.toNat + 32 ≤ x.toNat ∧ x.toNat < req.toNat + 416) s₁ s₉ :=
      (show SymFrame (fun x => WSpan (req + 32 + i * 48 + 0) 1 x ∨ WSpan (req + 32 + i * 48 + 1) 1 x ∨
        WSpan (req + 32 + i * 48 + 2) 1 x ∨ WSpan (req + 32 + i * 48 + 8) 8 x ∨ WSpan (req + 32 + i * 48 + 16) 8 x ∨
        WSpan (req + 32 + i * 48 + 24) 8 x ∨ WSpan (req + 32 + i * 48 + 32) 8 x ∨
        WSpan (req + 32 + i * 48 + 40) 8 x) s₁ s₉ by svm_frame_close).weaken fun x hx => by
          rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
          all_goals exact inreq _ _ x (by decide) hx
    have mi := cell_toNat (arr := arr) i8 (by omega)
    have step : SymFrame (fun x => (req.toNat + 32 ≤ x.toNat ∧ x.toNat < req.toNat + 416) ∨
        inSpanNat (arr + i * 8) 8 x) s s₉ :=
      ((SymFrame.of_eq_writeU64 hs₁).trans f19).weaken fun x hx =>
        hx.elim (fun h' => .inr (wspan_range h' (by omega))) .inl
    subst hcur
    have hlt : 6 + i.toNat < specs.length := by omega
    have ag9 (x : Ptr) (lo : ACC_MEM_LO.toNat ≤ x.toNat) : s₉.mem x = s0.mem x :=
      (step.mem x fun hc' => by
        rcases hc' with hc' | hc' | hc'
        · omega
        · have := hc'.2
          omega
        · have := hc'.2
          omega).trans (ag x lo)
    have lo0 := hv.aboveAccLo
    have pk := hv.accPtr_toNat (Nat.le_of_lt hlt)
    have nd := nonDup_of_marker_on_validInput hv hlt ((ag _ (by omega)).symm.trans hreq)
    have room := Percolator.Verify.PromiseCoreKernelFootprints.slot_room hv hlt nd
    have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have c80 := u64_add_toNat_noWrap (a := accPtr input specs (6 + i.toNat)) (b := ABI.accDataLenOffset) (by omega)
    have hnx : nxt = accPtr input specs (6 + (i + 1).toNat) := by
      have a := ((nextCursor_ok_iff ..).mp hcursor).2
      have b' := ((nextCursor_ok_iff ..).mp (hv.nextCursor_at hlt)).2
      rw [e, ← Nat.add_assoc, b', a, show s₉.readU8 _ = s0.readU8 _ from ag9 _ (by omega),
        readU64_eq_of_memEqRange (s1 := s₉) (s2 := s0) (by omega) fun x hx => ag9 x (by
          have := hx.1
          omega)]
    have keep (p : Ptr) (lo : s.stackSp.toNat ≤ p.toNat) (up : p.toNat + 8 ≤ req.toNat) :
        s₉.readU64 p = s.readU64 p :=
      step.readU64_preserved lo (by omega) fun _ hx hw => by
        have : (8 : UInt64).toNat = 8 := rfl
        have ⟨_, _⟩ := hx
        rcases hw with hw | hw
        · have := hw.1
          omega
        · have := hw.1
          omega
    have ca0 : (ctx + 0).toNat = ctx.toNat := by
      rw [u64_add_0]
    have ca16 : (ctx + 16).toNat = ctx.toNat + 16 :=
      u64_add_toNat_noWrap (a := ctx) (b := 16) (by
        have : (16 : UInt64).toNat = 16 := rfl
        omega)
    obtain ⟨a8, a24, a32, a40⟩ := ctx_cells (ctx := ctx) (by omega)
    simp only [StackStep] at hstack
    have ih := prep_mkt_dex nxt ctx (i + 1) s0 s₉ t r hv ag9 geo (by omega)
      ((keep _ (by omega) (by omega)).trans c0)
      ((keep _ (by omega) (by omega)).trans c8)
      ((keep _ (by omega) (by omega)).trans c16)
      ((keep _ (by omega) (by omega)).trans c24)
      ((keep _ (by omega) (by omega)).trans c32)
      ((keep _ (by omega) (by omega)).trans c40)
      hk hn hnx (UInt64.le_iff_toNat_le.mpr (by omega)) hDexNw hIxNw h
    intro j hjLo hjHi
    by_cases hEq : j = i
    · subst hEq
      have d88 : (88 : UInt64).toNat = 88 := rfl
      have o16 : Market.dexOff.toNat = 16 := rfl
      have dP := u64_add_toNat_noWrap (a := accPtr input specs (6 + j.toNat)) (b := 88) (by omega)
      have hDataEq : AccountView.dataPtr (accPtr input specs (6 + j.toNat)) =
          accPtr input specs (6 + j.toNat) + 88 := rfl
      have mDexP := u64_add_toNat_noWrap (a := accPtr input specs (6 + j.toNat) + 88)
        (b := Market.dexOff) (by omega)
      have hL : readPubkey s0 (AccountView.dataPtr (accPtr input specs (6 + j.toNat)) + Market.dexOff) =
          readPubkey s (AccountView.dataPtr (accPtr input specs (6 + j.toNat)) + Market.dexOff) :=
        readPubkey_eq_of_memEqRange (by
          rw [hDataEq]
          omega) fun x hx => (ag x (by
            have := hx.1
            rw [hDataEq] at this
            omega)).symm
      have hR : readPubkey s dexPtr = readPubkey s0 dexPtr :=
        readPubkey_eq_of_memEqRange hDexNw.2 fun x hx => ag x (Nat.le_trans hDexNw.1 hx.1)
      have hMode : s0.readU8 (ixPtr + (2 + j * 18)) = 0 ∨ s0.readU8 (ixPtr + (2 + j * 18)) = 1 ∨
          s0.readU8 (ixPtr + (2 + j * 18)) = 4 := by
        rw [c16] at hreq_1
        have hM18 : (j * 18).toNat = j.toNat * 18 := by
          rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hOff : (2 + j * 18).toNat = 2 + j.toNat * 18 := by
          rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, hM18, Nat.mod_eq_of_lt (by omega)]
        have hIxP := u64_add_toNat_noWrap (a := ixPtr) (b := 2 + j * 18) (by omega)
        have hF1 := SymFrame.of_eq_writeU64 hs₁
        have hAg1 : s₁.readU8 (ixPtr + (2 + j * 18)) = s.readU8 (ixPtr + (2 + j * 18)) :=
          hF1.mem _ (fun hn => hn.elim (fun hlt => absurd hlt (by omega)) fun hw => by
            have := wspan_range hw (by omega)
            omega)
        have hAgM : s₁.readU8 (ixPtr + (2 + j * 18)) = s0.readU8 (ixPtr + (2 + j * 18)) :=
          hAg1.trans (ag (ixPtr + (2 + j * 18)) (by omega))
        rw [hAgM] at hreq_1
        rcases hreq_1.1 with (h0 | h1) | h4
        · exact .inl h0
        · exact .inr (.inl h1)
        · exact .inr (.inr h4)
      exact ⟨hL.trans (hkey.trans hR), hMode⟩
    · have hGt : i.toNat < j.toNat := Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp hjLo)
        (fun h' => hEq (UInt64.toNat_inj.mp h'.symm))
      exact ih j (UInt64.le_iff_toNat_le.mpr (by omega)) hjHi
  · intro j hjLo hjHi
    exact absurd (UInt64.lt_of_le_of_lt hjLo hjHi) (c40 ▸ hc_1)
  · intro j hjLo hjHi
    have hLt := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt hjLo hjHi)
    have hGe : 8 ≤ i.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
    omega
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
  have _ := Percolator.Core.Kernels.Specs.succ_toNat i8
  have h8 : MAX_LEGS.toNat = 8 := rfl
  omega

structure TwmSlot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) (i : Fin n) (sz : UInt64) (mg : UInt32) : Prop where
  nd : b.nonDup i = true
  wr : metaIsWritable ms (b.key i) = true
  old : c.accts (b.key i) = some (b.acct i)
  own : (b.acct i).owner = pid
  len : (b.acct i).data.size = sz.toNat
  mag : byteArrayReadU32 (b.acct i).data 0 = mg
  valid : SpanValid (b.dataPtr i.val) sz

theorem TwmSlot.of_checks {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c ms sg ix pid n}
    {i : Fin n} {sz : UInt64} {mg : UInt32} {u : SvmState}
    (nd : b.nonDup i = true) (fit : 4 ≤ sz.toNat)
    (same : ∀ x : Ptr, inSpanNat (b.slotPtr i.val) 92 x → u.mem x = b.sPre.mem x)
    (wr : u.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0)
    (own : accOwner u (b.slotPtr i.val) = pid)
    (len : u.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
    (mag : u.readU32 (b.dataPtr i.val) = mg) :
    TwmSlot b i sz mg := by
  obtain ⟨a, old, facts⟩ := b.unpack_owned_magic_slot_of_agree nd fit same own len mag
  obtain rfl := AgaveAuto.acctOrEmpty_eq_of_lookup old
  have hI := b.slot_info nd
  have hOff : ABI.accIsWritableOffset.toNat = 2 := rfl
  have e := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accIsWritableOffset) (by omega)
  exact ⟨nd, hI.2.2.2.2.2.2.2.2.1.mp fun h => wr ((same _ ⟨by omega, by omega⟩).trans h), old,
    facts.1, facts.2.1, facts.2.2.1, facts.2.2.2⟩

theorem TwmSlot.disj {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c ms sg ix pid n}
    {i j : Fin n} {si sj : UInt64} {mi mj : UInt32}
    (x : TwmSlot b i si mi) (y : TwmSlot b j sj mj) (ne : i ≠ j) :
    spansDisjoint (b.dataPtr i.val) si (b.dataPtr j.val) sj :=
  b.lift_disj_data ne x.nd y.nd (Nat.le_of_eq x.len.symm) (Nat.le_of_eq y.len.symm)

theorem TwmSlot.quad {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c ms sg ix pid n}
    {iD iT iL im : Fin n}
    (dex : TwmSlot b iD Dex.size MAGIC_DEX)
    (tk : TwmSlot b iT PflOff.size MAGIC_PORTFOLIO)
    (lp : TwmSlot b iL PflOff.size MAGIC_PORTFOLIO)
    (mk : TwmSlot b im Market.size MAGIC_MARKET)
    (dT : iD ≠ iT) (dL : iD ≠ iL) (dM : iD ≠ im) (mT : im ≠ iT) (mL : im ≠ iL) (tL : iT ≠ iL) :
    QF (quad (b.dataPtr iD.val) (b.dataPtr iT.val) (b.dataPtr iL.val) (b.dataPtr im.val)) :=
  ⟨Bool.rec ⟨dex.valid, mk.valid, lp.valid, dex.disj mk dM, dex.disj lp dL, mk.disj lp mL⟩
    ⟨dex.valid, mk.valid, tk.valid, dex.disj mk dM, dex.disj tk dT, mk.disj tk mT⟩,
    Bool.rec (lp.disj tk tL.symm) (tk.disj lp tL)⟩

theorem TwmSlot.unch {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c ms sg ix pid n}
    {i : Fin n} {sz : UInt64} {mg : UInt32} (x : TwmSlot b i sz mg)
    {s1 s2 : SvmState}
    (h : AccMemUnchanged s1 s2 (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) :
    AccMemUnchanged s1 s2 (b.dataPtr i.val) sz := by
  rwa [x.len, UInt64.ofNat_toNat] at h

structure TwmMidCore {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length) (sPost : SvmState)
    (k mktArr ctxBuf : UInt64) (sP sC : SvmState) : Prop where
  l6 : 6 ≤ ms.length
  k1 : 1 ≤ k.toNat
  hk : k ≤ MAX_LEGS
  hkByte : k.toNat = (byteArrayRead ix 1).toNat
  hLenK : 6 + k.toNat ≤ ms.length
  hIxK : 2 + 18 * k.toNat ≤ ix.size
  dex : TwmSlot b ⟨0, by omega⟩ Dex.size MAGIC_DEX
  tko : TwmSlot b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lpo : TwmSlot b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  hNe13 : b.key ⟨1, by omega⟩ ≠ b.key ⟨3, by omega⟩
  hTkDex : (PortfolioHeader.readBytes (b.acct ⟨1, by omega⟩).data).dex = b.key ⟨0, by omega⟩
  hLpDex : (PortfolioHeader.readBytes (b.acct ⟨3, by omega⟩).data).dex = b.key ⟨0, by omega⟩
  nd5 : b.nonDup ⟨5, by omega⟩ = true
  wr5 : metaIsWritable ms (b.key ⟨5, by omega⟩) = true
  hCtxSz : 16 + 16 * k.toNat ≤ (b.acct ⟨5, by omega⟩).data.size
  mkt : ∀ j : UInt64, j < k → ∃ h : 6 + j.toNat < ms.length,
    TwmSlot b ⟨6 + j.toNat, h⟩ Market.size MAGIC_MARKET ∧
    (Market.readBytes (b.acct ⟨6 + j.toNat, h⟩).data).dex = b.key ⟨0, by omega⟩ ∧
    sP.readU64 (mktArr + j * 8) = b.slotPtr (6 + j.toNat)
  hModeOk : ∀ j : Nat, j < k.toNat →
    (matcherOfferAt ix j).1 = 0 ∨ (matcherOfferAt ix j).1 = 1 ∨ (matcherOfferAt ix j).1 = 4
  agP : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sP.mem x = b.sPre.mem x
  acc : MemStackOr sP sC (b.inDirtySlots [5])
  oth : ∀ i : Fin ms.length, b.nonDup i = true → i.val ≠ 5 →
    AccMemUnchanged sP sC (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)
  stk : ∀ x : Ptr, sP.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sC.mem x = sP.mem x
  geo : 60000 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ mktArr.toNat ∧
    mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧ sP.stackSp.toNat ≤ ctxBuf.toNat
  run : ∃ pidPtr after trail,
    Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
      (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) (b.dataPtr 5)
      ((MatcherRetHeader.readBytes (b.acct ⟨5, by omega⟩).data).seq + 1)
      pidPtr (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) after trail
      ctxBuf mktArr k sC = .ok () sPost

theorem twm_mid_core {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hH : Impl.tradeWithMatcherEntry ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () sPost) :
    ∃ (k mktArr ctxBuf : UInt64) (sP sC : SvmState),
      TwmMidCore (fullB hB pid) sPost k mktArr ctxBuf sP sC := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid hCpi hB
  have hsp : (serializeTxWithCpi c ms sg ix pid hCpi).stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 ∧ 65536 ≤ STACK_MEM_HI.toNat := by
    decide
  generalize hs : serializeTxWithCpi c ms sg ix pid hCpi = s at hH hv hsp
  rw [Impl.tradeWithMatcherEntry_eq] at hH
  obtain ⟨hL, accs, hSlots, _, hH⟩ := withPrefixWithDup_ok (by decide) (fun _ => trivial) hv hH
  obtain ⟨a0, n0⟩ := hSlots 0
  obtain ⟨a1, n1⟩ := hSlots 1
  obtain ⟨a2, n2⟩ := hSlots 2
  obtain ⟨a3, n3⟩ := hSlots 3
  obtain ⟨a4, n4⟩ := hSlots 4
  obtain ⟨a5, n5⟩ := hSlots 5
  have hLenAdd : UInt64.ofNat ((txAccSpecs c ms sg).length - 6) + 6 =
      UInt64.ofNat (txAccSpecs c ms sg).length := UInt64.toNat_inj.mp (by
    have hlt := hv.lenLt64
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      show (6 : UInt64).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega : (txAccSpecs c ms sg).length - 6 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hL, Nat.mod_eq_of_lt hlt])
  unfold Impl.tradeWithMatcherBody at hH
  simp only [a0, a1, a2, a3, a4, a5, hLenAdd, prepOffersLoopDsl_eq, validateMatcherHeaderDsl_eq,
    settleOffersLoopDsl_eq, invokeMatcher1Dsl_eq_dsl, invokeMatcher3Dsl_eq_dsl] at hH
  svm_symexec hH using [checkMatcher_ok_core, getClockSlot_foot]
  obtain ⟨afterMkts, sP, hPrep, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨_, _, hEq5, _, _, _⟩ := checkMatcher_ok_core _ _ _ _ _ _ hcheckMatcher
  obtain ⟨g1, g2, g3, g4, sp18⟩ : ctxBuf.toNat + 56 = reqBuf.toNat ∧ reqBuf.toNat + 416 = mktArr.toNat ∧
      mktArr.toNat + 64 = s.stackSp.toNat ∧ s₁₈.stackSp.toNat ≤ ctxBuf.toNat ∧
      ctxBuf.toNat ≤ s₁₈.stackSp.toNat + 40 := by svm_frame_arith
  have ag4 (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) : s₄.mem x = s.mem x := by
    have hF4 := SymFrame.of_eq_writeU64 hs₄
    have hSp3 : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := by svm_frame_arith
    have hOut : ¬ WSpan (ctxBuf + 40) 8 x := fun hy => by
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have := u64_add_toNat_noWrap (a := ctxBuf) (b := 40) (by omega)
      have := wspan_range hy (by omega)
      omega
    have h3 : s₃.mem x = s.mem x := by simp only [hs₁, hs₂, hs₃, withStackSp]
    exact (hF4.mem x (fun h => h.elim (fun hlt => absurd hlt (by omega)) hOut)).trans h3
  have ag18s (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) : s₁₈.mem x = s.mem x :=
    (hframe.weaken_below (V := fun _ => False) (by
      foot_sub [UInt64.toNat_sub _ reqBuf, UInt64.toNat_sub _ ctxBuf])).mem x fun h =>
        h.elim (fun lt => absurd lt (by omega)) id
  have c0 : s₁₈.readU64 (ctxBuf + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) := by
    svm_frame_close
  have c8 : s₁₈.readU64 (ctxBuf + 8) = afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size := by
    svm_frame_close
  have c16 : s₁₈.readU64 (ctxBuf + 16) = afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 := by
    svm_frame_close
  have c24 : s₁₈.readU64 (ctxBuf + 24) = mktArr := by svm_frame_close
  have c32 : s₁₈.readU64 (ctxBuf + 32) = reqBuf := by svm_frame_close
  have hkStore : s₄.readU64 (ctxBuf + 40) =
      (s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)).toUInt64 := by
    rw [hs₄, readU64_writeU64_same']
    simp only [hs₁, hs₂, hs₃, withStackSp, SvmState.readU8]
  generalize hkEq : s₄.readU64 (ctxBuf + 40) = k at *
  have c40 : s₁₈.readU64 (ctxBuf + 40) = k := by svm_frame_close
  have len6 : 6 ≤ ms.length := txAccSpecs_length c ms sg ▸ hL
  let b : TxSlotBundle c ms sg ix pid ms.length := fullB hB pid
  have bm (x : Ptr) : b.sPre.mem x = s.mem x := hs ▸ rfl
  have bnd {i : Fin ms.length} (h : ((txAccSpecs c ms sg)[i.val]'(by
      simpa only [txAccSpecs_length] using i.isLt)).isDup = false) : b.nonDup i = true := by
    simpa only [b, fullB, Bool.not_eq_true']
  have hIxLt : ix.size < 2 ^ 64 := by
    have := hB.2.2
    omega
  have hIx20 : 20 ≤ ix.size := by
    have h20 := UInt64.le_iff_toNat_le.mp hreq.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt] at h20
    exact h20
  have hIxByte1 : s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 := by
    have hPre := serializeTx_ix_byte c ms sg ix pid hB.2.2 (show (1 : Nat) < ix.size by omega)
    exact (bm _).symm.trans hPre
  have hkByte : k.toNat = (byteArrayRead ix 1).toNat := by
    have hKVal : k = (byteArrayRead ix 1).toUInt64 := hkStore.trans (congrArg UInt8.toUInt64 hIxByte1)
    rw [hKVal]
    exact UInt8.toNat_toUInt64 (byteArrayRead ix 1)
  have k1 : 1 ≤ k.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hn : 6 + k.toNat ≤ (txAccSpecs c ms sg).length := twm_add_k_le (by decide) k8 hv.lenLt64 hreq_2
  have hLenK : 6 + k.toNat ≤ ms.length := txAccSpecs_length c ms sg ▸ hn
  have hIxK : 2 + 18 * k.toNat ≤ ix.size := by
    have h3 := UInt64.le_iff_toNat_le.mp hreq_3
    have hMul : (k * 18).toNat = k.toNat * 18 := by
      rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hAdd : (2 + k * 18).toNat = 2 + k.toNat * 18 := by
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, hMul, Nat.mod_eq_of_lt (by omega)]
    rw [hAdd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt] at h3
    omega
  obtain ⟨fP, spP, rfl, -, entP, hhP⟩ := prep_mkt (nthCursorAt ACC_MEM_LO (txAccSpecs c ms sg) 6) ctxBuf 0 s s₁₈ sP
    afterMkts hv (fun x lo => ag18s x (by omega)) ⟨by omega, by omega, by omega⟩ (by omega) c8 c24 c32 c40 hreq_1.2 hn
    rfl (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hPrep
  have agP (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) : sP.mem x = s.mem x :=
    (fP.mem x fun h => h.elim (fun lt => absurd lt (by omega)) fun w => absurd w.2 (by omega)).trans (ag18s x lo)
  have pidEq (u : SvmState) (ag : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      readPubkey u (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) = pid := by
    have pidAt := CpiCallerFrame.afterAccsPtr_toNat hv
    have nwI := hv.noWrap
    have : (8 : UInt64).toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)) (b := 8) (by omega)
    have := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8)
      (b := UInt64.ofNat ix.size) (by omega)
    rw [readPubkey_eq_of_memEqRange (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
      (s2 := s) (by omega) fun _ hx => ag _ (Nat.le_trans (by omega) hx.1)]
    exact hs ▸ (serializeTxWithCpi_readPubkey ..).trans (serializeTx_progId_eq c ms sg ix pid hB)
  have own {i : Fin ms.length} {sz : UInt64} {mg : UInt32} {u : SvmState} (nd : b.nonDup i = true)
      (fit : 4 ≤ sz.toNat) (ag : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x)
      (wr : u.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0)
      (ow : accOwner u (b.slotPtr i.val) =
        readPubkey u (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size))
      (ln : u.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz) (mg' : u.readU32 (b.dataPtr i.val) = mg) :=
    TwmSlot.of_checks (b := b) nd fit (fun x hx => (ag x (Nat.le_trans (b.slot_info nd).1 hx.1)).trans (bm x).symm) wr
      (ow.trans (pidEq u ag)) ln mg'
  have dex : TwmSlot b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    own (bnd n0) (by decide) (fun x lo => ag4 x (by omega)) hrequireWritable howned howned_1 howned_2
  have tko : TwmSlot b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    own (bnd n1) (by decide) (fun x lo => ag4 x (by omega)) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lpo : TwmSlot b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    own (bnd n3) (by decide) (fun x lo => ag4 x (by omega)) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  obtain ⟨hPre, room, hHdr⟩ := prep_slots b hv bm agP
  have r0 := room (n := 0) (by omega) n0
  have r3 := room (n := 3) (by omega) n3
  have r5 := room (n := 5) (by omega) n5
  have hDexKeyNw : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat ∧
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat + 32 ≤ 2 ^ 64 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) (b := ABI.accKeyOffset) (by omega)
    change ACC_MEM_LO.toNat ≤ (_ + ABI.accKeyOffset).toNat ∧ (_ + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
    omega
  have hIxNw : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat ∧
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat + 2 + 18 * k.toNat ≤ 2 ^ 64 := by
    have pidAt := CpiCallerFrame.afterAccsPtr_toNat hv
    have nwI := hv.noWrap
    have : (8 : UInt64).toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)) (b := 8) (by omega)
    have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
    rw [hIxN] at nwI
    omega
  have hMktDexRaw := prep_mkt_dex (nthCursorAt ACC_MEM_LO (txAccSpecs c ms sg) 6) ctxBuf 0 s s₁₈ sP
    (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (6 + k.toNat)) hv
    (fun x lo => ag18s x (by omega)) ⟨by omega, by omega, by omega⟩ (by omega) c0 c8 c16 c24 c32 c40 hreq_1.2 hn
    rfl (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hDexKeyNw hIxNw hPrep
  have rk (p : Ptr) : readPubkey s p = readPubkey b.sPre p := by
    dsimp only [readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8]
    simp only [bm]
  have rk4 {p : Ptr} (lo : ACC_MEM_LO.toNat ≤ p.toNat) (nw : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey s₄ p = readPubkey s p :=
    readPubkey_eq_of_memEqRange (a := p) nw fun x hx => ag4 x (Nat.le_trans top.1 (Nat.le_trans lo hx.1))
  have hKey (i : Fin ms.length) (nd : b.nonDup i = true) :
      readPubkey s (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    (rk _).trans (b.lift_read_keyPtr nd)
  have hKeyP (i : Fin ms.length) (ndi : b.nonDup i = true) :
      readPubkey sP (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
    have hi := b.slot_info ndi
    have : ABI.accKeyOffset.toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accKeyOffset) (by omega)
    have hEq := readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (b.slotPtr i.val)) (s1 := sP) (s2 := b.sPre) (by
      change (_ + ABI.accKeyOffset).toNat + 32 ≤ _
      omega) fun x hx => (agP x (by
        have := hx.1
        change (_ + ABI.accKeyOffset).toNat ≤ _ at this
        omega)).trans (bm x).symm
    exact hEq.trans (b.lift_read_keyPtr ndi)
  have hKeyNe (i : Fin ms.length) (ndi : b.nonDup i = true) (hNe5 : i.val ≠ 5) :
      readPubkey sP (AccountView.keyPtr (b.slotPtr i.val)) ≠
        readPubkey sP (AccountView.keyPtr (b.slotPtr 5)) := by
    rw [hKeyP i ndi, hKeyP ⟨5, by omega⟩ (bnd n5)]
    exact b.key_ne (Fin.ne_of_val_ne hNe5) ndi (bnd n5)
  have mko (j : UInt64) (hj : j < k) : ∃ h : 6 + j.toNat < ms.length,
      TwmSlot b ⟨6 + j.toNat, h⟩ Market.size MAGIC_MARKET ∧
      (Market.readBytes (b.acct ⟨6 + j.toNat, h⟩).data).dex = b.key ⟨0, by omega⟩ ∧
      sP.readU64 (mktArr + j * 8) = b.slotPtr (6 + j.toNat) := by
    obtain ⟨hn', nd, cell, _, ag, wr, ow, ln, mg⟩ := entP j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hj
    have h6j : 6 + j.toNat < ms.length := txAccSpecs_length c ms sg ▸ hn'
    have oM := own (i := ⟨6 + j.toNat, h6j⟩) (bnd nd) (by decide) ag wr ow ln mg
    have hMRead := Market.readBytes_eq_read_pre b oM.nd (Nat.le_of_eq oM.len.symm)
    have hDexRaw := (hMktDexRaw j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hj).1
    exact ⟨h6j, oM, (congrArg Market.dex hMRead).trans
      ((rk _).symm.trans (hDexRaw.trans (hKey ⟨0, by omega⟩ (bnd n0)))), cell⟩
  have hModeOk (j : Nat) (hj : j < k.toNat) :
      (matcherOfferAt ix j).1 = 0 ∨ (matcherOfferAt ix j).1 = 1 ∨ (matcherOfferAt ix j).1 = 4 := by
    have hjU : UInt64.ofNat j < k := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj)
    have hM := (hMktDexRaw (UInt64.ofNat j) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hjU).2
    have hOffEq : (2 + UInt64.ofNat j * 18 : UInt64) = UInt64.ofNat (2 + 18 * j) := u64_offer_off j (by omega)
    have hByte := serializeTx_ix_byte c ms sg ix pid hB.2.2 (show 2 + 18 * j < ix.size by omega)
    have hEqB : s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + (2 + UInt64.ofNat j * 18)) =
        byteArrayRead ix (2 + 18 * j) := by
      rw [hOffEq]
      exact (bm _).symm.trans hByte
    rw [hEqB] at hM
    exact hM
  have spP : sP.stackSp.toNat = s₁₈.stackSp.toNat := congrArg UInt64.toNat spP
  have i5 := b.slot_info (i := ⟨5, by omega⟩) (bnd n5)
  have hCtxSz : 16 + 16 * k.toNat ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) (b := ABI.accDataLenOffset)
      (by omega)
    have e6 : s₄.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct ⟨5, by omega⟩).data.size :=
      (readU64_eq_of_memEqRange (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5 + ABI.accDataLenOffset)
        (by omega) fun x hx => (ag4 x (by
          have := hx.1
          omega)).trans (bm x).symm).trans i5.2.2.2.2.2.2.1
    change s₅.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5 + ABI.accDataLenOffset) ≥ _ at hreq_5
    rw [hEq5, e6] at hreq_5
    have fit := UInt64.le_iff_toNat_le.mp hreq_5
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat'] at fit
    simp only [UInt64.reduceToNat] at fit
    omega
  have hPreSeqEq : s₅.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) +
      MatcherRetHeader.seqOff) = (MatcherRetHeader.readBytes (b.acct ⟨5, by omega⟩).data).seq := by
    have hNd5 : b.nonDup ⟨5, by omega⟩ = true := bnd n5
    have hHRead := MatcherRetHeader.readBytes_eq_read_pre b hNd5 (by
      have : MatcherRetHeader.size.toNat = 16 := rfl
      omega)
    rw [hHRead, hEq5]
    have d88 : ABI.accDataOffset.toNat = 88 := rfl
    have s8 : MatcherRetHeader.seqOff.toNat = 8 := rfl
    have hD5 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) (b := ABI.accDataOffset) (by omega)
    have hD5Eq : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) =
        accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5 + ABI.accDataOffset := rfl
    have hSeqNw := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5))
      (b := MatcherRetHeader.seqOff) (by
        rw [hD5Eq]
        omega)
    exact readU64_eq_of_memEqRange
      (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) + MatcherRetHeader.seqOff)
      (s1 := s₄) (s2 := b.sPre) (by
        rw [hSeqNw, hD5Eq]
        omega) fun x hx => (ag4 x (by
        have := hx.1
        rw [hSeqNw, hD5Eq] at this
        omega)).trans (bm x).symm
  obtain ⟨pidPtr, after, trail, sC, stk, acc, oth, spC_lo, spC_hi, run⟩ :
      ∃ pidPtr after trail sC,
      (∀ x : Ptr, sP.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sC.mem x = sP.mem x) ∧
      MemStackOr sP sC (b.inDirtySlots [5]) ∧ (∀ i : Fin ms.length, b.nonDup i = true → i.val ≠ 5 →
        AccMemUnchanged sP sC (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) ∧
      60000 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ ctxBuf.toNat ∧
      Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
        (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) (b.dataPtr 5)
        ((MatcherRetHeader.readBytes (b.acct ⟨5, by omega⟩).data).seq + 1)
        pidPtr (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) after trail
        ctxBuf mktArr k sC = .ok () sPost := by
    have h5v : (5 : Fin 6).val = 5 := rfl
    rw [h5v] at hH
    rw [hPreSeqEq] at hH
    split at hH
    case' isTrue =>
      rename_i hge
      svm_symexec hH using [isNonDupAcc]
      obtain ⟨_, sC, hCall, hH⟩ := (bind_ok_iff ..).mp hH
      have hlt : 6 + k.toNat < (txAccSpecs c ms sg).length := by
        have : (7 : UInt64).toNat = 7 := rfl
        have := twm_add_k_le (by decide) k8 hv.lenLt64 hge
        omega
      have := hv.accPtr_toNat (Nat.le_of_lt hlt)
      have nd6 := nonDup_of_marker_on_validInput hv hlt ((agP _ (by omega)).symm.trans hreq_6)
      have r6 := room hlt nd6
      have h256 : (256 : UInt64).toNat = 256 := rfl
      have hSetup : MatcherCpiSetup sP 256 (b.slotPtr 5) [b.slotPtr (6 + k.toNat), b.slotPtr 3] := by
        refine ⟨by decide, by simp [matcherMetas, matcherInfos, h256], ⟨by omega, by omega⟩,
          fun a ha => ?_, fun a ha => ?_⟩
        · simp only [matcherInfos, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact ⟨r5.1, Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
              (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) r5.2)))⟩
          · exact ⟨r6.1, Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
              (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) r6.2)))⟩
          · exact ⟨r3.1, Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
              (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) r3.2)))⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hKeyNe ⟨6 + k.toNat, txAccSpecs_length c ms sg ▸ hlt⟩ (bnd nd6)
              (show 6 + k.toNat ≠ 5 by omega)
          · exact hKeyNe ⟨3, by omega⟩ (bnd n3) (show (3 : Nat) ≠ 5 by decide)
      obtain ⟨spC_st, stk, acc, oth⟩ := invokeMatcher_bundle_frame b (by omega) (bnd n5) hSetup
        (hHdr (n := 5) (by omega) n5) top.1 hCall
      have hSpC := spC_st
      dsimp only [StackStep] at hSpC
      exact ⟨_, _, _, sC, stk, acc, oth, by omega, by omega, hH⟩
    case' isFalse =>
      obtain ⟨_, sC, hCall, hH⟩ := (bind_ok_iff ..).mp hH
      have h112 : (112 : UInt64).toNat = 112 := rfl
      have hSetup : MatcherCpiSetup sP 112 (b.slotPtr 5) [] := by
        refine ⟨by decide, by simp [matcherMetas, matcherInfos, h112], ⟨by omega, by omega⟩,
          fun a ha => ?_, fun _ ha => nomatch ha⟩
        simp only [matcherInfos, List.mem_singleton] at ha
        subst ha
        exact ⟨r5.1, Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
          (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) r5.2)))⟩
      obtain ⟨spC_st, stk, acc, oth⟩ := invokeMatcher_bundle_frame b (by omega) (bnd n5) hSetup
        (hHdr (n := 5) (by omega) n5) top.1 hCall
      have hSpC := spC_st
      dsimp only [StackStep] at hSpC
      exact ⟨_, _, _, sC, stk, acc, oth, by omega, by omega, hH⟩
  have hKeyLo (i : Fin ms.length) (nd : b.nonDup i = true) :
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr i.val)).toNat ∧
        (AccountView.keyPtr (b.slotPtr i.val)).toNat + 32 ≤ 2 ^ 64 := by
    have hi := b.slot_info nd
    have : ABI.accKeyOffset.toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accKeyOffset) (by omega)
    change ACC_MEM_LO.toNat ≤ (_ + ABI.accKeyOffset).toNat ∧ (_ + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
    omega
  have hNe13 : b.key ⟨1, by omega⟩ ≠ b.key ⟨3, by omega⟩ := fun hEq => by
    have ⟨lo1, nw1⟩ := hKeyLo ⟨1, by omega⟩ (bnd n1)
    have ⟨lo3, nw3⟩ := hKeyLo ⟨3, by omega⟩ (bnd n3)
    exact hkeyNe ((rk4 lo1 nw1).trans (((hKey ⟨1, by omega⟩ (bnd n1)).trans hEq).trans
      ((hKey ⟨3, by omega⟩ (bnd n3)).symm.trans (rk4 lo3 nw3).symm)))
  have hPflRead (i : Fin ms.length) (o : TwmSlot b i PflOff.size MAGIC_PORTFOLIO) :
      PortfolioHeader.readBytes (b.acct i).data = PortfolioHeader.read b.sPre (b.dataPtr i.val) :=
    PortfolioHeader.readBytes_eq_read_pre b o.nd (Nat.le_trans (by decide) (Nat.le_of_eq o.len.symm))
  have hPflDexLo (i : Fin ms.length) (o : TwmSlot b i PflOff.size MAGIC_PORTFOLIO) :
      ACC_MEM_LO.toNat ≤ (b.dataPtr i.val + PortfolioHeader.dexOff).toNat ∧
        (b.dataPtr i.val + PortfolioHeader.dexOff).toNat + 32 ≤ 2 ^ 64 := by
    have hi := b.slot_info o.nd
    have : ABI.accDataOffset.toNat = 88 := rfl
    have : PortfolioHeader.dexOff.toNat + 32 ≤ PflOff.size.toNat := by decide
    have hLen := o.len
    have hD := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataOffset) (by omega)
    have hDEq : b.dataPtr i.val = b.slotPtr i.val + ABI.accDataOffset := rfl
    have := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := PortfolioHeader.dexOff) (by
      rw [hDEq]
      omega)
    rw [hDEq] at *
    omega
  have hTkDex : (PortfolioHeader.readBytes (b.acct ⟨1, by omega⟩).data).dex = b.key ⟨0, by omega⟩ := by
    have ⟨lo1, nw1⟩ := hPflDexLo ⟨1, by omega⟩ tko
    have ⟨lo0, nw0⟩ := hKeyLo ⟨0, by omega⟩ (bnd n0)
    exact (congrArg PortfolioHeader.dex (hPflRead ⟨1, by omega⟩ tko)).trans
      ((rk _).symm.trans ((rk4 lo1 nw1).symm.trans (hkey.trans ((rk4 lo0 nw0).trans (hKey ⟨0, by omega⟩ (bnd n0))))))
  have hLpDex : (PortfolioHeader.readBytes (b.acct ⟨3, by omega⟩).data).dex = b.key ⟨0, by omega⟩ := by
    have ⟨lo3, nw3⟩ := hPflDexLo ⟨3, by omega⟩ lpo
    have ⟨lo0, nw0⟩ := hKeyLo ⟨0, by omega⟩ (bnd n0)
    exact (congrArg PortfolioHeader.dex (hPflRead ⟨3, by omega⟩ lpo)).trans
      ((rk _).symm.trans ((rk4 lo3 nw3).symm.trans (hkey_1.trans ((rk4 lo0 nw0).trans (hKey ⟨0, by omega⟩ (bnd n0))))))
  have wr5 : metaIsWritable ms (b.key ⟨5, by omega⟩) = true :=
    i5.2.2.2.2.2.2.2.2.1.mp fun h => hrequireWritable_3
      ((ag4 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5 + ABI.accIsWritableOffset) (by
      have := i5.1
      have : ABI.accIsWritableOffset.toNat = 2 := rfl
      have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5)
        (b := ABI.accIsWritableOffset) (by omega)
      omega)).trans ((bm _).symm.trans h))
  exact ⟨k, mktArr, ctxBuf, sP, sC, ⟨len6, k1, hreq_1.2, hkByte, hLenK, hIxK, dex, tko, lpo,
    hNe13, hTkDex, hLpDex, bnd n5, wr5, hCtxSz,
    mko, hModeOk, fun x lo => (agP x lo).trans (bm x).symm, acc, oth, stk,
    ⟨spC_lo, spC_hi, by omega, by omega, by omega⟩, _, _, _, run⟩⟩

theorem twm_extract_of_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {sPost : SvmState}
    {k mktArr ctxBuf : UInt64} {sP sC : SvmState}
    (M : TwmMidCore b sPost k mktArr ctxBuf sP sC) :
    (∀ j : Nat, j < k.toNat → ∃ h : 6 + j < ms.length,
      TwmSlot b ⟨6 + j, h⟩ Market.size MAGIC_MARKET ∧
      (Market.readBytes (b.acct ⟨6 + j, h⟩).data).dex = b.key ⟨0, Nat.lt_of_lt_of_le (by decide) M.l6⟩ ∧
      TR (quad (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) (b.dataPtr (6 + j))) b.sPre sPost) ∧
    MemStackOr b.sPre sPost (fun x => b.inDirtySlots [5] x ∨ b.inDirtyDataSlots (offered k) x) := by
  obtain ⟨pidPtr, after, trail, tail⟩ := M.run
  obtain ⟨g0, g1, g2, g3, g4⟩ := M.geo
  have l6 := M.l6
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp M.hk
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have qf (m : Ptr) (hm : ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat)) :
      QF (quad (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) m) := by
    obtain ⟨j, hj, rfl⟩ := hm
    obtain ⟨_, o, -, -⟩ := M.mkt j hj
    have q := TwmSlot.quad M.dex M.tko M.lpo o (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 by decide))
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 3 by decide)) (Fin.ne_of_val_ne (show 0 ≠ 6 + j.toNat by omega))
      (Fin.ne_of_val_ne (show 6 + j.toNat ≠ 1 by omega)) (Fin.ne_of_val_ne (show 6 + j.toNat ≠ 3 by omega))
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 3 by decide))
    exact q
  have sep (m m' : Ptr) (hm : ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat))
      (hm' : ∃ j : UInt64, j < k ∧ m' = b.dataPtr (6 + j.toNat)) (ne : m ≠ m') :
      spansDisjoint m Market.size m' Market.size := by
    obtain ⟨j, hj, rfl⟩ := hm
    obtain ⟨j', hj', rfl⟩ := hm'
    obtain ⟨_, o, -, -⟩ := M.mkt j hj
    obtain ⟨_, o', -, -⟩ := M.mkt j' hj'
    have d := o.disj o' fun e => ne (by rw [show 6 + j.toNat = 6 + j'.toNat from congrArg Fin.val e])
    exact d
  obtain ⟨R, _, fr, _⟩ := tail_rel qf sep g0 g1 g2 g3 M.hk (fun j hj => by
    obtain ⟨_, -, -, cell⟩ := M.mkt j hj
    have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
    have ja := cell_toNat (arr := mktArr) j8 (by omega)
    have : (8 : UInt64).toNat = 8 := rfl
    exact ⟨j, hj, by
      rw [readU64_eq_of_memEqRange (s1 := sC) (s2 := sP) (by omega) fun _ hx =>
        M.stk _ (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega)), cell]
      rfl⟩) tail
  have unch {i : Fin ms.length} {sz : UInt64} {mg : UInt32} (o : TwmSlot b i sz mg) (ne : i.val ≠ 5) :
      AccMemUnchanged b.sPre sC (b.dataPtr i.val) sz := fun x hx =>
    (M.agP x (Nat.le_trans o.valid.1 hx.1)).symm.trans (o.unch (M.oth i o.nd ne) x hx)
  have loop {x : Ptr} (lw : LoopW (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3)
      (fun m => ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat)) x) :
      ∃ (i : Fin ms.length) (sz : UInt64) (mg : UInt32),
        TwmSlot b i sz mg ∧ i.val ∈ offered k ∧ i.val ≠ 5 ∧
        inSpan (b.dataPtr i.val) sz x := by
    obtain ⟨m, ⟨j, hj, rfl⟩, cw⟩ := lw
    obtain ⟨_, o, -, -⟩ := M.mkt j hj
    have jk := UInt64.lt_iff_toNat_lt.mp hj
    rcases callW_spans (qf _ ⟨j, hj, rfl⟩) cw with h | h | h | h
    · exact ⟨_, _, _, o, by simp [offered, jk], show 6 + j.toNat ≠ 5 by omega, h⟩
    · exact ⟨_, _, _, M.dex, by simp [offered], show (0 : Nat) ≠ 5 by decide, h⟩
    · exact ⟨_, _, _, M.tko, by simp [offered], show (1 : Nat) ≠ 5 by decide, h⟩
    · exact ⟨_, _, _, M.lpo, by simp [offered], show (3 : Nat) ≠ 5 by decide, h⟩
  have hFrame : MemStackOr b.sPre sPost (fun x => b.inDirtySlots [5] x ∨ b.inDirtyDataSlots (offered k) x) :=
    fun x hx =>
      have hi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun lt => hx (.inl lt)
      (fr x hi fun lw => let ⟨i, _, _, o, hi', _, h⟩ := loop lw
        hx (.inr (.inr ⟨i, hi', o.nd, o.len.symm ▸ ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
          (Nat.le_add_right _ _) _)⟩⟩))).trans
        ((M.acc x fun h => hx (h.imp_right .inl)).trans (M.agP x hi))
  refine ⟨?_, hFrame⟩
  intro j hj
  have hjU : UInt64.ofNat j < k := UInt64.lt_iff_toNat_lt.mpr (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hj)
  have hjToNat : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨h6j, oM, hMDex, -⟩ := M.mkt (UInt64.ofNat j) hjU
  have h6j' : 6 + j < ms.length := hjToNat ▸ h6j
  have hIdxEq : (⟨6 + (UInt64.ofNat j).toNat, h6j⟩ : Fin ms.length) = ⟨6 + j, h6j'⟩ :=
    Fin.ext (congrArg (6 + ·) hjToNat)
  rw [hIdxEq] at oM hMDex
  refine ⟨h6j', oM, hMDex, ?_⟩
  have uD := unch M.dex (show (0 : Nat) ≠ 5 by decide)
  have uT := unch M.tko (show (1 : Nat) ≠ 5 by decide)
  have uL := unch M.lpo (show (3 : Nat) ≠ 5 by decide)
  have uM := unch oM (show 6 + j ≠ 5 by omega)
  have hMem : ∃ j' : UInt64, j' < k ∧ b.dataPtr (6 + j) = b.dataPtr (6 + j'.toNat) :=
    ⟨UInt64.ofNat j, hjU, by rw [hjToNat]⟩
  have pre := TA.ofUnch (qf _ hMem) uD uM (fun x => by
    cases x
    · exact uL
    · exact uT) (show sC.stackSp.toNat ≤ STACK_MEM_HI.toNat by omega)
  exact pre.toTR.trans (R _ hMem)

private theorem twm_pflTotals_post {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {sPost : SvmState}
    {i : Fin ms.length} (o : TwmSlot b i PflOff.size MAGIC_PORTFOLIO)
    (rb : TxCommitFrame.SlotReadback b sPost i)
    (hLocks : PflExact (PortfolioHeader.read b.sPre (b.dataPtr i.val)) (legs b.sPre (b.dataPtr i.val)) →
      PflExact (PortfolioHeader.read sPost (b.dataPtr i.val)) (legs sPost (b.dataPtr i.val)))
    (hEx : pflTotalsExact (c.acctOrEmpty (b.key i)).data) :
    pflTotalsExact ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data := by
  have hPre : PortfolioHeader.readBytes (c.acctOrEmpty (b.key i)).data =
      PortfolioHeader.read b.sPre (b.dataPtr i.val) :=
    PortfolioHeader.readBytes_eq_read_pre b o.nd (Nat.le_trans (by decide) (Nat.le_of_eq o.len.symm))
  have hPost : PortfolioHeader.readBytes ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data =
      PortfolioHeader.read sPost (b.dataPtr i.val) :=
    rb.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (Nat.le_of_eq o.len.symm))
  rw [pflTotalsExact_iff_pflExact] at hEx ⊢
  rw [hPost]
  have hPreEx : PflExact (PortfolioHeader.read b.sPre (b.dataPtr i.val)) (legs b.sPre (b.dataPtr i.val)) := by
    rw [← hPre]
    exact pflExact_congr (fun j hj => (readLegBytes_eq_read_pre b o.nd o.valid o.old o.len j hj).symm) hEx
  exact pflExact_congr (fun j hj => readLegBytes_eq_read_post b rb o.old o.len j hj) (hLocks hPreEx)

private theorem twm_mkt_post {c : Chain} {pid : Pubkey}
    {dex takerPfl takerOwner lpPfl matcherProg matcherCtx : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : TxSlotBundle c (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest) sg ix pid
      (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest).length)
    (hDexPre : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0))
    (hDexPost : Dex.readBytes ((commitTx c
      (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest) sg sPost).acctOrEmpty
      dex.key).data = Dex.read sPost (b.dataPtr 0))
    {j : Nat} {h6j : 6 + j < (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest).length}
    (mS : TwmSlot b ⟨6 + j, h6j⟩ Market.size MAGIC_MARKET)
    (rbM : TxCommitFrame.SlotReadback b sPost ⟨6 + j, h6j⟩)
    (hMDex : (Market.readBytes (b.acct ⟨6 + j, h6j⟩).data).dex = dex.key)
    (hTrJ : TR (quad (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) (b.dataPtr (6 + j))) b.sPre sPost)
    {mkt : TxAccMeta} (hGet : rest[j]? = some mkt) :
    let ms := dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    m0.dex = dex.key ∧
    ∃ m', (commitTx c ms sg sPost).accts mkt.key = some m' ∧ mktRulesFrozen m0 (Market.readBytes m'.data) := by
  let ms := dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest
  have hjRest : j < rest.length := by
    simp only [List.length_cons] at h6j
    omega
  have hGet' : rest[j]? = some (ms[6 + j]'h6j) := by
    rw [List.getElem?_eq_getElem hjRest]
    congr 1
    have hComm : 6 + j = j + 6 := Nat.add_comm 6 j
    have h6j' : j + 6 < ms.length := hComm ▸ h6j
    exact Eq.trans (show rest[j] = ms[j + 6]'h6j' by simp only [ms, List.getElem_cons_succ])
      (by simp only [hComm])
  have hMktEq : b.key ⟨6 + j, h6j⟩ = mkt.key :=
    congrArg TxAccMeta.key (Option.some.inj (hGet'.symm.trans hGet))
  let m' := (commitTx c ms sg sPost).acctOrEmpty (b.key ⟨6 + j, h6j⟩)
  have hMJPre : Market.readBytes (c.acctOrEmpty (b.key ⟨6 + j, h6j⟩)).data =
      Market.read b.sPre (b.dataPtr (6 + j)) :=
    Market.readBytes_eq_read_pre b mS.nd (Nat.le_of_eq mS.len.symm)
  have hMJPost : Market.readBytes m'.data = Market.read sPost (b.dataPtr (6 + j)) :=
    rbM.readStruct (svm_codec Market) (Nat.le_of_eq mS.len.symm)
  have hDmJ : DM trOk true true
      (Dex.readBytes (c.acctOrEmpty dex.key).data)
      (Dex.readBytes ((commitTx c ms sg sPost).acctOrEmpty dex.key).data)
      (Market.readBytes (c.acctOrEmpty (b.key ⟨6 + j, h6j⟩)).data) (Market.readBytes m'.data) := by
    rw [hDexPre, hDexPost, hMJPre, hMJPost]
    exact hTrJ.dm
  rw [← hMktEq]
  exact ⟨hMDex, m', rbM.lookup, dm_to_mktRulesFrozen hDmJ⟩

private theorem twm_auth_of_run {c : Chain} {pid : Pubkey}
    {dex takerPfl takerOwner lpPfl matcherProg matcherCtx : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest) sg ix)
    (hH : Impl.tradeWithMatcherEntry ACC_MEM_LO
      (serializeTxWithCpi c (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest)
        sg ix pid hCpi) = .ok () sPost) :
    let pT0 := PortfolioHeader.readBytes (c.acctOrEmpty takerPfl.key).data
    let pL0 := PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data
    pT0.owner = takerOwner.key ∧ takerOwner.key ∈ sg ∧
    pL0.matcherCtx = matcherCtx.key ∧ pL0.matcherCtx ≠ Pubkey.zero ∧
    (c.acctOrEmpty matcherProg.key).executable = true ∧ matcherProg.key ≠ pid ∧
    (c.acctOrEmpty matcherCtx.key).owner = matcherProg.key := by
  obtain ⟨_, -, -, -, hSig, ⟨tA, htA, _, htO⟩, ⟨lA, hlA, _, hlC, hlNz⟩,
    ⟨mA, hmA, hmEx⟩, hProgNe, ⟨xA, hxA, hxOwn⟩, -⟩ :=
    tradeWithMatcherEntry_auth_spec hB hCpi hH
  have htE : c.acctOrEmpty takerPfl.key = tA := AgaveAuto.acctOrEmpty_eq_of_lookup htA
  have hlE : c.acctOrEmpty lpPfl.key = lA := AgaveAuto.acctOrEmpty_eq_of_lookup hlA
  have hmE : c.acctOrEmpty matcherProg.key = mA := AgaveAuto.acctOrEmpty_eq_of_lookup hmA
  have hxE : c.acctOrEmpty matcherCtx.key = xA := AgaveAuto.acctOrEmpty_eq_of_lookup hxA
  exact ⟨htE ▸ htO, hSig, hlE ▸ hlC, hlE ▸ hlNz, hmE ▸ hmEx, hProgNe, hxE ▸ hxOwn⟩

private theorem twm_commit_dex {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {sPost : SvmState}
    {iD i1 i3 iM : Fin ms.length}
    (dexS : TwmSlot b iD Dex.size MAGIC_DEX)
    (rb0 : TxCommitFrame.SlotReadback b sPost iD)
    (m0S : TwmSlot b iM Market.size MAGIC_MARKET)
    (rbM0 : TxCommitFrame.SlotReadback b sPost iM)
    (hTr0 : TR (quad (b.dataPtr iD.val) (b.dataPtr i1.val) (b.dataPtr i3.val) (b.dataPtr iM.val)) b.sPre sPost) :
    let d' := (commitTx c ms sg sPost).acctOrEmpty (b.key iD)
    let d0 := Dex.readBytes (c.acctOrEmpty (b.key iD)).data
    Dex.readBytes (c.acctOrEmpty (b.key iD)).data = Dex.read b.sPre (b.dataPtr iD.val) ∧
    Dex.readBytes d'.data = Dex.read sPost (b.dataPtr iD.val) ∧
    (commitTx c ms sg sPost).accts (b.key iD) = some d' ∧
    dexIdentFrozen d0 (Dex.readBytes d'.data) ∧
    dexBucketSum (Dex.readBytes d'.data) = dexBucketSum d0 ∧
    (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) := by
  let d' := (commitTx c ms sg sPost).acctOrEmpty (b.key iD)
  have hDexPre : Dex.readBytes (c.acctOrEmpty (b.key iD)).data = Dex.read b.sPre (b.dataPtr iD.val) :=
    Dex.readBytes_eq_read_pre b dexS.nd (Nat.le_of_eq dexS.len.symm)
  have hDexPost : Dex.readBytes d'.data = Dex.read sPost (b.dataPtr iD.val) :=
    rb0.readStruct (svm_codec Dex) (Nat.le_of_eq dexS.len.symm)
  have hM0Pre : Market.readBytes (c.acctOrEmpty (b.key iM)).data = Market.read b.sPre (b.dataPtr iM.val) :=
    Market.readBytes_eq_read_pre b m0S.nd (Nat.le_of_eq m0S.len.symm)
  have hM0Post : Market.readBytes ((commitTx c ms sg sPost).acctOrEmpty (b.key iM)).data =
      Market.read sPost (b.dataPtr iM.val) :=
    rbM0.readStruct (svm_codec Market) (Nat.le_of_eq m0S.len.symm)
  have hDm0 : DM trOk true true
      (Dex.readBytes (c.acctOrEmpty (b.key iD)).data) (Dex.readBytes d'.data)
      (Market.readBytes (c.acctOrEmpty (b.key iM)).data)
      (Market.readBytes ((commitTx c ms sg sPost).acctOrEmpty (b.key iM)).data) := by
    rw [hDexPre, hDexPost, hM0Pre, hM0Post]
    exact hTr0.dm
  have hSol := dm_to_dexSolvent hDm0 (fun _ hk => hk)
  exact ⟨hDexPre, hDexPost, rb0.lookup, dm_to_dexIdentFrozen hDm0, hSol.1, hSol.2⟩

private theorem twm_commit_pfl {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {sPost : SvmState}
    {i : Fin ms.length} (o : TwmSlot b i PflOff.size MAGIC_PORTFOLIO)
    (rb : TxCommitFrame.SlotReadback b sPost i)
    (hId : ((PortfolioHeader.read sPost (b.dataPtr i.val)).magic,
        (PortfolioHeader.read sPost (b.dataPtr i.val)).dex) =
      ((PortfolioHeader.read b.sPre (b.dataPtr i.val)).magic,
        (PortfolioHeader.read b.sPre (b.dataPtr i.val)).dex))
    (hLocks : PflExact (PortfolioHeader.read b.sPre (b.dataPtr i.val)) (legs b.sPre (b.dataPtr i.val)) →
      PflExact (PortfolioHeader.read sPost (b.dataPtr i.val)) (legs sPost (b.dataPtr i.val))) :
    (commitTx c ms sg sPost).accts (b.key i) = some ((commitTx c ms sg sPost).acctOrEmpty (b.key i)) ∧
    (PortfolioHeader.readBytes ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data).magic =
      (PortfolioHeader.readBytes (c.acctOrEmpty (b.key i)).data).magic ∧
    (PortfolioHeader.readBytes ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data).dex =
      (PortfolioHeader.readBytes (c.acctOrEmpty (b.key i)).data).dex ∧
    (pflTotalsExact (c.acctOrEmpty (b.key i)).data →
      pflTotalsExact ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data) := by
  have hPre : PortfolioHeader.readBytes (c.acctOrEmpty (b.key i)).data =
      PortfolioHeader.read b.sPre (b.dataPtr i.val) :=
    PortfolioHeader.readBytes_eq_read_pre b o.nd (Nat.le_trans (by decide) (Nat.le_of_eq o.len.symm))
  have hPost : PortfolioHeader.readBytes ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data =
      PortfolioHeader.read sPost (b.dataPtr i.val) :=
    rb.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (Nat.le_of_eq o.len.symm))
  refine ⟨rb.lookup, ?_, ?_, twm_pflTotals_post o rb hLocks⟩
  · rw [hPost, hPre]
    exact congrArg Prod.fst hId
  · rw [hPost, hPre]
    exact congrArg Prod.snd hId

private theorem twm_commit_frame {c : Chain} {pid : Pubkey}
    {dex takerPfl takerOwner lpPfl matcherProg matcherCtx : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : TxSlotBundle c (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest) sg ix pid
      (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest).length)
    (hFull : ∀ j (hj : j < (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest).length),
      ((txAccSpecs c (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest) sg)[j]'(
        txAccSpecs_length .. ▸ hj)).isDup = false →
      b.nonDup ⟨j, hj⟩ = true)
    (hLive : Live c (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest))
    {k : UInt64} (hkByte : k.toNat = (byteArrayRead ix 1).toNat)
    (hLenK : 6 + k.toNat ≤ (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest).length)
    (hFrame : MemStackOr b.sPre sPost (fun x => b.inDirtySlots [5] x ∨ b.inDirtyDataSlots (offered k) x))
    (key : Pubkey) (h0 : key ≠ dex.key) (h1 : key ≠ takerPfl.key) (h3 : key ≠ lpPfl.key)
    (h5 : key ≠ matcherCtx.key)
    (hRest : ∀ j, j < (byteArrayRead ix 1).toNat → ∀ mkt, rest[j]? = some mkt → key ≠ mkt.key) :
    (commitTx c (dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest) sg sPost).accts key =
      c.accts key := by
  let ms := dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest
  have hFrameSlots : MemStackOr b.sPre sPost (b.inDirtySlots (5 :: offered k)) :=
    hFrame.weaken fun x hx => by
      rcases hx with ⟨i, hi, hnd, hIn⟩ | hD
      · exact ⟨i, List.mem_singleton.mp hi ▸ List.mem_cons_self, hnd, hIn⟩
      · obtain ⟨i, hi, hnd, hIn⟩ := b.inDirtyDataSlots_sub_inDirtySlots hD
        exact ⟨i, List.mem_cons_of_mem _ hi, hnd, hIn⟩
  refine commitTx_eq_of_inDirtySlots b hFull hLive hFrameSlots fun i _ hki hiDirty => ?_
  simp only [offered, List.mem_cons, List.mem_map, List.mem_range] at hiDirty
  rcases hiDirty with hEq5 | hEq0 | hEq1 | hEq3 | ⟨j, hj, hEqJ⟩
  · exact h5 (hki.symm.trans (congrArg b.key (Fin.ext hEq5 : i = ⟨5, by simp⟩)))
  · exact h0 (hki.symm.trans (congrArg b.key (Fin.ext hEq0 : i = ⟨0, by simp⟩)))
  · exact h1 (hki.symm.trans (congrArg b.key (Fin.ext hEq1 : i = ⟨1, by simp⟩)))
  · exact h3 (hki.symm.trans (congrArg b.key (Fin.ext hEq3 : i = ⟨3, by simp⟩)))
  · have h6j : 6 + j < ms.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) hLenK
    have hjRest : j < rest.length := by
      simp only [ms, List.length_cons] at h6j
      omega
    have hGet : rest[j]? = some (ms[6 + j]'h6j) := by
      rw [List.getElem?_eq_getElem hjRest]
      congr 1
      have hComm : 6 + j = j + 6 := Nat.add_comm 6 j
      have h6j' : j + 6 < ms.length := hComm ▸ h6j
      exact Eq.trans (show rest[j] = ms[j + 6]'h6j' by simp only [ms, List.getElem_cons_succ])
        (by simp only [hComm])
    exact hRest j (hkByte ▸ hj) (ms[6 + j]'h6j) hGet
      (hki.symm.trans (congrArg b.key (Fin.ext hEqJ.symm : i = ⟨6 + j, h6j⟩)))

private theorem inSpan_of_rec {p x : Ptr} {sz : UInt64} (hV : SpanValid p sz)
    (h : TxCpiFrameAuto.Rec p sz.toNat x) : inSpan p sz x := by
  unfold TxCpiFrameAuto.Rec at h
  have hr := wspan_range h (Nat.le_of_lt hV.2)
  exact ⟨UInt64.le_iff_toNat_le.mpr hr.1, hr.2⟩

private theorem inSpan_of_solventW_mkt {m x : Ptr} (hV : SpanValid m Market.size)
    (h : SolventW m x) : inSpan m Market.size x := by
  unfold SolventW at h
  have hMsz : Market.size.toNat = 464 := rfl
  have hNw := hV.2
  by_cases hle : m.toNat ≤ x.toNat
  · have hSub := UInt64.toNat_sub_of_le x m (UInt64.le_iff_toNat_le.mpr hle)
    exact ⟨UInt64.le_iff_toNat_le.mpr hle, by omega⟩
  · exfalso
    have := m.toNat_lt
    have := x.toNat_lt
    have hSub : (x - m).toNat = 2 ^ 64 - m.toNat + x.toNat := by
      rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem disj_not_both {p s1 q s2 x : UInt64}
    (hD : spansDisjoint p s1 q s2) (h1 : inSpan p s1 x) (h2 : inSpan q s2 x) : False := by
  unfold spansDisjoint at hD
  have h1a : p.toNat ≤ x.toNat := h1.1
  have h1b : x.toNat < p.toNat + s1.toNat := h1.2
  have h2a : q.toNat ≤ x.toNat := h2.1
  have h2b : x.toNat < q.toNat + s2.toNat := h2.2
  rcases hD with h | h
  · omega
  · omega

private theorem not_tradeW_of_disj {d m p q r sz : UInt64} {x : Ptr}
    (hVd : SpanValid d Dex.size) (hVm : SpanValid m Market.size)
    (hVp : SpanValid p PflOff.size) (hVq : SpanValid q PflOff.size)
    (hD0 : spansDisjoint d Dex.size r sz) (hDm : spansDisjoint m Market.size r sz)
    (hDp : spansDisjoint p PflOff.size r sz) (hDq : spansDisjoint q PflOff.size r sz)
    (hx : inSpan r sz x) : ¬ TradeW SolventW d m p q x := by
  intro hw
  unfold TradeW at hw
  rcases hw with hd | hm | hp | hq
  · exact disj_not_both hD0 (inSpan_of_rec hVd hd) hx
  · exact disj_not_both hDm (inSpan_of_solventW_mkt hVm hm) hx
  · exact disj_not_both hDp (inSpan_of_rec hVp hp) hx
  · exact disj_not_both hDq (inSpan_of_rec hVq hq) hx

private theorem twm_quotes_and_im_of_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {sPost : SvmState}
    {k mktArr ctxBuf : UInt64} {sP sC : SvmState}
    (M : TwmMidCore b sPost k mktArr ctxBuf sP sC) :
    let preSeq := (MatcherRetHeader.readBytes (b.acct ⟨5, Nat.lt_of_lt_of_le (by decide) M.l6⟩).data).seq
    matcherHeaderValid (MatcherRetHeader.read sC (b.dataPtr 5)) (preSeq + 1) ∧
    (∀ j : Nat, j < k.toNat →
      let (mode, takerIsLong, maxQty, limitPrice) := matcherOfferAt ix j
      let q : DslTrailAndMatcher.MatcherQuote :=
        ⟨sC.readU64 (b.dataPtr 5 + UInt64.ofNat (16 + 16 * j)),
         sC.readU64 (b.dataPtr 5 + UInt64.ofNat (24 + 16 * j))⟩
      matcherQuoteValid maxQty limitPrice (takerIsBuyingOf mode takerIsLong) q) ∧
    ((matcherOfferAt ix (k.toNat - 1)).1 = 0 →
      pflImOk (PortfolioHeader.read sPost (b.dataPtr 1)) ∧
      pflImOk (PortfolioHeader.read sPost (b.dataPtr 3))) ∧
    (∀ x : Ptr, inSpan (b.dataPtr 5) (UInt64.ofNat (16 + 16 * k.toNat)) x → sPost.mem x = sC.mem x) := by
  obtain ⟨pidPtr, after, trail, tail⟩ := M.run
  obtain ⟨g0, g1, g2, g3, g4⟩ := M.geo
  have l6 := M.l6
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp M.hk
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid b.hB
  have hTop : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have i5 := b.slot_info (i := ⟨5, by omega⟩) M.nd5
  dsimp only at i5
  have hD5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := by
    have : ABI.accDataOffset.toNat = 88 := rfl
    exact u64_add_toNat_noWrap (a := b.slotPtr 5) (b := ABI.accDataOffset) (by omega)
  have hMcSzLt : 16 + 16 * k.toNat < 2 ^ 64 := by omega
  have hVmc : SpanValid (b.dataPtr 5) (UInt64.ofNat (16 + 16 * k.toNat)) := by
    refine ⟨by omega, ?_⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMcSzLt]
    have := M.hCtxSz
    omega
  have hA := CpiCallerFrame.afterAccsPtr_toNat hv
  have hNw := hv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIx8 := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)) (b := 8) (by omega)
  have hIxLt : ix.size < 2 ^ 64 := by
    have := b.hB.2.2
    omega
  have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
  have hVix : SpanValid (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) (UInt64.ofNat ix.size) := by
    refine ⟨by omega, ?_⟩
    rw [hIxN] at hNw ⊢
    omega
  have hSlotBeforeIx (i : Fin ms.length) (ndi : b.nonDup i = true) :
      (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 ≤
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat := by
    have hiLt : i.val < (txAccSpecs c ms sg).length := by
      rw [txAccSpecs_length]
      exact i.isLt
    have hOff := accOffsetNat_add_stride_le_total (accs := txAccSpecs c ms sg) hiLt
    have hP := hv.accPtr_toNat (Nat.le_of_lt hiLt)
    have hStr := CpiCallerFrame.nonDup_stride_ge hv hiLt (b.hNonDup i ndi)
    have hF := txAccSpecs_nonDup_fields c ms sg i.isLt (b.hNonDup i ndi)
    have hSz := b.hB.2.1 (ms[i.val]'i.isLt) (List.getElem_mem i.isLt)
    have hDLN : ((txAccSpecs c ms sg)[i.val]'hiLt).dataLen.toNat =
        (c.acctOrEmpty (ms[i.val]'i.isLt).key).data.size := by
      rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
        omega)]
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val).toNat + 88 +
      (c.acctOrEmpty (ms[i.val]'i.isLt).key).data.size + 10240 ≤
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat
    omega
  have hIxAgC (x : Ptr) (hx : inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) (UInt64.ofNat ix.size) x) :
      sC.mem x = b.sPre.mem x := by
    have hxLo : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat ≤ x.toNat := hx.1
    have hNot5 : ¬ b.inDirtySlots [5] x := fun ⟨j, hj, ndj, hIn⟩ => by
      have hEq5 : j = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hj)
      subst hEq5
      have hBef := hSlotBeforeIx ⟨5, by omega⟩ ndj
      have hIn2 := hIn.2
      have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      dsimp only at hBef hIn2
      omega
    exact (M.acc x (fun hn => hn.elim (fun hlt => absurd hlt (by omega)) hNot5)).trans (M.agP x (by omega))
  unfold Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail at tail
  obtain ⟨_, sH, hHdr, tail⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨hM, hSt, hSq, hSH⟩ := matcherHeader_valid hHdr
  subst sH
  svm_symexec tail
  have hC0 : sC₁₃.readU64 (ctxBuf + 0) = afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 := by svm_frame_close
  have hC8 : sC₁₃.readU64 (ctxBuf + 8) = mktArr := by svm_frame_close
  have hC16 : sC₁₃.readU64 (ctxBuf + 16) = b.dataPtr 5 := by svm_frame_close
  have hC24 : sC₁₃.readU64 (ctxBuf + 24) = k := by svm_frame_close
  have hC32 : sC₁₃.readU64 (ctxBuf + 32) = argsBuf := by svm_frame_close
  obtain ⟨hAr1, hAr2, hSp13⟩ : argsBuf.toNat + 40 = freshCtx.toNat ∧ freshCtx.toNat + 40 = sC.stackSp.toNat ∧
      sC₁₃.stackSp.toNat = argsBuf.toNat := by svm_frame_arith
  have fT : SymFrame (inSpanNat ctxBuf 40) sC sC₁₃ := hframe.weaken_below (by
    foot_sub [UInt64.toNat_sub _ freshCtx, UInt64.toNat_sub _ argsBuf, UInt64.toNat_sub _ ctxBuf, inSpanNat])
  have hAg13 (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) : sC₁₃.mem x = sC.mem x :=
    fT.mem x fun h => h.elim (fun lt => absurd lt (by omega)) fun hw => by
      have := hw.2
      omega
  have hMkt13 (j : UInt64) (hj : j < k) : sC₁₃.readU64 (mktArr + j * 8) = sC.readU64 (mktArr + j * 8) := by
    have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
    have ja := cell_toNat (arr := mktArr) j8 (by omega)
    exact readU64_eq_of_memEqRange (a := mktArr + j * 8) (by omega) fun x hx =>
      fT.mem x fun h => h.elim (fun lt => absurd lt (by
        have := hx.1
        omega)) fun hw => by
          have := hx.1
          have := hw.2
          omega
  have hMktC (j : UInt64) (hj : j < k) : sC.readU64 (mktArr + j * 8) = b.slotPtr (6 + j.toNat) := by
    obtain ⟨_, -, -, cell⟩ := M.mkt j hj
    have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
    have ja := cell_toNat (arr := mktArr) j8 (by omega)
    exact (readU64_eq_of_memEqRange (a := mktArr + j * 8) (s1 := sC) (s2 := sP) (by omega) fun _ hx =>
      M.stk _ (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega))).trans cell
  have hDisj5 (i : Fin ms.length) (sz : UInt64) (mg : UInt32) (o : TwmSlot b i sz mg) (hne : i.val ≠ 5) :
      spansDisjoint (b.dataPtr i.val) sz (b.dataPtr 5) (UInt64.ofNat (16 + 16 * k.toNat)) :=
    b.lift_disj_data (Fin.ne_of_val_ne hne) o.nd M.nd5 (Nat.le_of_eq o.len.symm) (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMcSzLt]
      exact M.hCtxSz)
  have hDisjIx (i : Fin ms.length) (sz : UInt64) (mg : UInt32) (o : TwmSlot b i sz mg) :
      spansDisjoint (b.dataPtr i.val) sz (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) (UInt64.ofNat ix.size) := by
    have hBef := hSlotBeforeIx i o.nd
    have hi := b.slot_info o.nd
    have hDi : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
      have : ABI.accDataOffset.toNat = 88 := rfl
      exact u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataOffset) (by omega)
    left
    rw [hDi, ← o.len]
    omega
  have hMcNoW : ∀ m : Ptr, (∃ j : UInt64, j < k ∧ m = AccountView.dataPtr (sC.readU64 (mktArr + j * 8))) →
      ∀ x, inSpan (b.dataPtr 5) (UInt64.ofNat (16 + 16 * k.toNat)) x →
        ¬ TradeW SolventW (b.dataPtr 0) m (b.dataPtr 1) (b.dataPtr 3) x ∧
        ¬ TradeW SolventW (b.dataPtr 0) m (b.dataPtr 3) (b.dataPtr 1) x := by
    intro m hM x hx
    obtain ⟨j, hj, rfl⟩ := hM
    rw [hMktC j hj]
    obtain ⟨_, oM, -, -⟩ := M.mkt j hj
    have hD0 := hDisj5 _ _ _ M.dex (show (0 : Nat) ≠ 5 by decide)
    have hD1 := hDisj5 _ _ _ M.tko (show (1 : Nat) ≠ 5 by decide)
    have hD3 := hDisj5 _ _ _ M.lpo (show (3 : Nat) ≠ 5 by decide)
    have hDm := hDisj5 _ _ _ oM (show (6 + j.toNat) ≠ 5 by omega)
    exact ⟨not_tradeW_of_disj M.dex.valid oM.valid M.tko.valid M.lpo.valid hD0 hDm hD1 hD3 hx,
      not_tradeW_of_disj M.dex.valid oM.valid M.lpo.valid M.tko.valid hD0 hDm hD3 hD1 hx⟩
  have hIxNoW : ∀ m : Ptr, (∃ j : UInt64, j < k ∧ m = AccountView.dataPtr (sC.readU64 (mktArr + j * 8))) →
      ∀ x, inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) (UInt64.ofNat ix.size) x →
        ¬ TradeW SolventW (b.dataPtr 0) m (b.dataPtr 1) (b.dataPtr 3) x ∧
        ¬ TradeW SolventW (b.dataPtr 0) m (b.dataPtr 3) (b.dataPtr 1) x := by
    intro m hM x hx
    obtain ⟨j, hj, rfl⟩ := hM
    rw [hMktC j hj]
    obtain ⟨_, oM, -, -⟩ := M.mkt j hj
    have hD0 := hDisjIx _ _ _ M.dex
    have hD1 := hDisjIx _ _ _ M.tko
    have hD3 := hDisjIx _ _ _ M.lpo
    have hDm := hDisjIx _ _ _ oM
    exact ⟨not_tradeW_of_disj M.dex.valid oM.valid M.tko.valid M.lpo.valid hD0 hDm hD1 hD3 hx,
      not_tradeW_of_disj M.dex.valid oM.valid M.lpo.valid M.tko.valid hD0 hDm hD3 hD1 hx⟩
  have hVtk : SpanValid (b.dataPtr 1) PortfolioHeader.size :=
    ⟨M.tko.valid.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) M.tko.valid.2⟩
  have hVlp : SpanValid (b.dataPtr 3) PortfolioHeader.size :=
    ⟨M.lpo.valid.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) M.lpo.valid.2⟩
  have hValAcc : SpanValid (b.dataPtr 0) Dex.size ∧ SpanValid (b.dataPtr 1) PflOff.size ∧
      SpanValid (b.dataPtr 3) PflOff.size ∧
      ∀ j : UInt64, j < k → SpanValid (AccountView.dataPtr (sC.readU64 (mktArr + j * 8))) Market.size :=
    ⟨M.dex.valid, M.tko.valid, M.lpo.valid, fun j hj => by
      rw [hMktC j hj]
      exact (M.mkt j hj).choose_spec.1.valid⟩
  obtain ⟨hQuotes, hIm, hPostMc⟩ := settle_quotes_and_im (s0 := sC) (ix := ix)
    hValAcc hMcNoW hIxNoW hVtk hVlp hVmc hVix hIxLt
    (fun n hn => by
      have hW := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) (b := UInt64.ofNat n) (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
      have hIn : inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) (UInt64.ofNat ix.size)
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat n) := by
        refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
        rw [hW, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hIxLt]
        omega
      exact (hIxAgC _ hIn).trans (serializeTx_ix_byte c ms sg ix pid b.hB.2.2 hn))
    (fun off hFit => by
      have hW := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8)
        (b := UInt64.ofNat off) (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
      have hEq := readU64_eq_of_memEqRange
        (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) (s1 := sC) (s2 := b.sPre)
        (by
          rw [hW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega) fun x hx => hIxAgC x (by
            have h1 := hx.1
            have h2 := hx.2
            rw [hW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1 h2
            refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
            omega)
      exact hEq.trans (twm_ix_readU64 b.hB hFit))
    M.hIxK M.hk M.k1 ⟨by omega, by omega, by omega⟩ 0 sC₁₃ sPost
    ⟨Nat.le_trans (by decide) (by omega : 59920 ≤ sC₁₃.stackSp.toNat), by omega⟩ hC0 hC8 hC16 hC24 hC32 hMkt13
    (fun x hx => hAg13 x (Nat.le_trans hVmc.1 hx.1))
    (fun x hx => hAg13 x (Nat.le_trans hVix.1 hx.1)) tail
  exact ⟨⟨hM, hSt, hSq⟩, fun j hj => hQuotes j (Nat.zero_le _) hj,
    hIm (Nat.lt_of_lt_of_le (by decide) M.k1), hPostMc⟩

theorem tradeWithMatcherAuthSolvencyAndFrame_proved : TradeWithMatcherAuthSolvencyAndFrame := by
  intro c pid ms sg ix hCpi S hLive hPos hOp hOk
  obtain ⟨sPost, hRun⟩ := coreOkWithCpi_true_iff.mp hOk
  have hH : Impl.tradeWithMatcherEntry ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () sPost := by
    have hR := dispatch_route_op_cpi (pid := pid) (hCpi := hCpi) S hPos
    rw [hOp] at hR
    exact hR.symm.trans hRun
  obtain ⟨k, mktArr, ctxBuf, sP, sC, M⟩ := twm_mid_core S hH
  have l6 := M.l6
  rcases ms with _ | ⟨dex, _ | ⟨takerPfl, _ | ⟨takerOwner, _ | ⟨lpPfl, _ | ⟨matcherProg, _ | ⟨matcherCtx, rest⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at l6) | skip
  let ms' := dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest
  have hExec : runCoreWithCpi c pid ms' sg ix hCpi = commitTx c ms' sg sPost := by
    unfold runCoreWithCpi executeChainTxnWithCpi
    dsimp only
    rw [hRun]
  obtain ⟨hMkts, hFrame⟩ := twm_extract_of_mid M
  obtain ⟨hHdrC, hQuotesC, hImPost, hPostMc⟩ := twm_quotes_and_im_of_mid M
  obtain ⟨h60, m0S, _, hTr0⟩ := hMkts 0 (Nat.lt_of_lt_of_le (by decide) M.k1)
  have hFunded : ExitViewAuto.ExistingFunded c ms' := hLive
  have rb {i : Fin ms'.length} {sz : UInt64} {mg : UInt32}
      (o : TwmSlot (fullB S pid) i sz mg) (hNe5 : i.val ≠ 5) :
      TxCommitFrame.SlotReadback (fullB S pid) sPost i :=
    (TxCommitFrame.readback_of_header ⟨o.nd, o.wr⟩ (hFunded.slot o.wr o.old)
      (hdr_keep hFrame o.nd fun hi => hNe5 (List.mem_singleton.mp hi))).1
  have rb0 := rb M.dex (show (0 : Nat) ≠ 5 by decide)
  have rb1 := rb M.tko (show (1 : Nat) ≠ 5 by decide)
  have rb3 := rb M.lpo (show (3 : Nat) ≠ 5 by decide)
  have rbM0 := rb m0S (show 6 + 0 ≠ 5 by decide)
  obtain ⟨hDexPre, hDexPost, hLd, hId, hSum, hSol⟩ :=
    twm_commit_dex (i1 := ⟨1, by simp⟩) (i3 := ⟨3, by simp⟩) M.dex rb0 m0S rbM0 hTr0
  obtain ⟨hLt, hTm, hTd, hExT⟩ :=
    twm_commit_pfl M.tko rb1 (hTr0.pp true).id (hTr0.pp true).locks
  obtain ⟨hLl, hLm, hLd', hExL⟩ :=
    twm_commit_pfl M.lpo rb3 (hTr0.pp false).id (hTr0.pp false).locks
  obtain ⟨hTkOwn, hSig, hLpCtx, hLpCtxNz, hProgExec, hProgNe, hCtxOwn⟩ := twm_auth_of_run S hH
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp M.hk
  have hLedger : (dexBucketLedger dex.key).total (commitTx c ms' sg sPost).accts =
      (dexBucketLedger dex.key).total c.accts := by
    have hOld0 : c.accts dex.key = some (fullB S pid |>.acct ⟨0, by simp⟩) := M.dex.old
    have hLd' : (commitTx c ms' sg sPost).accts dex.key = some ((commitTx c ms' sg sPost).acctOrEmpty dex.key) := hLd
    unfold DslLedger.KeyedLedger.total DslLedger.sumKeys dexBucketLedger
    simp only [DslLedger.sumKeys, hLd', hOld0, Nat.add_zero]
    exact hSum
  have hPflIm : (matcherOfferAt ix ((byteArrayRead ix 1).toNat - 1)).1 = 0 →
      pflImOk (PortfolioHeader.readBytes ((commitTx c ms' sg sPost).acctOrEmpty takerPfl.key).data) ∧
      pflImOk (PortfolioHeader.readBytes ((commitTx c ms' sg sPost).acctOrEmpty lpPfl.key).data) := by
    intro hLast0
    have hPostT : PortfolioHeader.readBytes ((commitTx c ms' sg sPost).acctOrEmpty takerPfl.key).data =
        PortfolioHeader.read sPost ((fullB S pid).dataPtr 1) :=
      rb1.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (Nat.le_of_eq M.tko.len.symm))
    have hPostL : PortfolioHeader.readBytes ((commitTx c ms' sg sPost).acctOrEmpty lpPfl.key).data =
        PortfolioHeader.read sPost ((fullB S pid).dataPtr 3) :=
      rb3.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (Nat.le_of_eq M.lpo.len.symm))
    rw [hPostT, hPostL]
    exact hImPost (M.hkByte ▸ hLast0)
  have hMcPost : ∀ mc', (commitTx c ms' sg sPost).accts matcherCtx.key = some mc' →
      16 + 16 * (byteArrayRead ix 1).toNat ≤ mc'.data.size →
      matcherHeaderValid (MatcherRetHeader.readBytes mc'.data)
        ((MatcherRetHeader.readBytes (c.acctOrEmpty matcherCtx.key).data).seq + 1) ∧
      ∀ j, j < (byteArrayRead ix 1).toNat → matcherQuoteBound ix mc'.data j := by
    intro mc' hLook hSzMc'
    have i5 := (fullB S pid).slot_info (i := ⟨5, by simp⟩) M.nd5
    dsimp only at i5
    have hTop : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hD5 : ((fullB S pid).dataPtr 5).toNat = ((fullB S pid).slotPtr 5).toNat + 88 := by
      have : ABI.accDataOffset.toNat = 88 := rfl
      exact u64_add_toNat_noWrap (a := (fullB S pid).slotPtr 5) (b := ABI.accDataOffset) (by omega)
    have hSzLt : 16 + 16 * k.toNat < 2 ^ 64 := by omega
    have hSzN : (UInt64.ofNat (16 + 16 * k.toNat)).toNat = 16 + 16 * k.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
    have hV5 : SpanValid ((fullB S pid).dataPtr 5) (UInt64.ofNat (16 + 16 * k.toNat)) := by
      refine ⟨by omega, ?_⟩
      rw [hSzN]
      have := M.hCtxSz
      omega
    have hByteC (n : Nat) (hn : n < 16 + 16 * k.toNat) :
        byteArrayRead mc'.data n = sC.mem ((fullB S pid).dataPtr 5 + UInt64.ofNat n) := by
      have h5Lt : 5 < ms'.length := by
        simp only [ms', List.length_cons]
        omega
      have hNd5F : ((txAccSpecs c ms' sg)[5]'(by
          rw [txAccSpecs_length]
          exact h5Lt)).isDup = false := (fullB S pid).hNonDup ⟨5, h5Lt⟩ M.nd5
      have hRb := commitTx_slot_readU8 c ms' sg sPost (j := 5) h5Lt rfl hNd5F M.wr5 hLook n
        (by
          have := M.hkByte
          omega)
      have hW := u64_add_toNat_noWrap (a := (fullB S pid).dataPtr 5) (b := UInt64.ofNat n) (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have := M.hCtxSz
        omega)
      have hIn : inSpan ((fullB S pid).dataPtr 5) (UInt64.ofNat (16 + 16 * k.toNat))
          ((fullB S pid).dataPtr 5 + UInt64.ofNat n) := by
        refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
        rw [hW, hSzN, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      exact hRb.trans (hPostMc _ hIn)
    have hU32C (off : Nat) (hFit : off + 4 ≤ 16 + 16 * k.toNat) :
        byteArrayReadU32 mc'.data off = sC.readU32 ((fullB S pid).dataPtr 5 + UInt64.ofNat off) := by
      have hOffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hRb := rb_u32_of_mem (ba := mc'.data) (s := sC) (p := (fullB S pid).dataPtr 5)
        (sz := UInt64.ofNat (16 + 16 * k.toNat)) (off := UInt64.ofNat off)
        (fun n hn => hByteC n (by rwa [hSzN] at hn)) hV5 (by
          rw [hSzN, hOffN]
          exact hFit)
      rwa [hOffN] at hRb
    have hU64C (off : Nat) (hFit : off + 8 ≤ 16 + 16 * k.toNat) :
        byteArrayReadU64 mc'.data off = sC.readU64 ((fullB S pid).dataPtr 5 + UInt64.ofNat off) := by
      have hOffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hRb := rb_u64_of_mem (ba := mc'.data) (s := sC) (p := (fullB S pid).dataPtr 5)
        (sz := UInt64.ofNat (16 + 16 * k.toNat)) (off := UInt64.ofNat off)
        (fun n hn => hByteC n (by rwa [hSzN] at hn)) hV5 (by
          rw [hSzN, hOffN]
          exact hFit)
      rwa [hOffN] at hRb
    refine ⟨?_, fun j hj => ?_⟩
    · have hHdrEq : MatcherRetHeader.readBytes mc'.data = MatcherRetHeader.read sC ((fullB S pid).dataPtr 5) := by
        unfold MatcherRetHeader.readBytes MatcherRetHeader.read
        have h0 := hU32C 0 (by omega)
        have h4 := hU32C 4 (by omega)
        have h8 := hU64C 8 (by omega)
        simp only [MatcherRetHeader.magicOff, MatcherRetHeader.statusOff, MatcherRetHeader.seqOff, UInt64.reduceToNat]
        rw [h0, h4, h8]
        rfl
      rw [hHdrEq]
      exact hHdrC
    · have hjK : j < k.toNat := M.hkByte.symm ▸ hj
      have hQ := hQuotesC j hjK
      have hM := M.hModeOk j hjK
      have hP := hU64C (16 + 16 * j) (by omega)
      have hS := hU64C (24 + 16 * j) (by omega)
      dsimp only [matcherQuoteBound, externalMatcherSpec, matcherLegQuoteAt]
      rw [hP, hS]
      exact ⟨hM, Nat.lt_of_lt_of_le hQ.2.2.1 hQ.2.2.2.1, hQ⟩
  refine ⟨dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, rest,
    (commitTx c ms' sg sPost).acctOrEmpty dex.key,
    (commitTx c ms' sg sPost).acctOrEmpty takerPfl.key,
    (commitTx c ms' sg sPost).acctOrEmpty lpPfl.key, rfl,
    M.hkByte ▸ M.k1, M.hkByte ▸ k8, M.hkByte ▸ M.hLenK, M.hkByte ▸ M.hIxK,
    M.hNe13, M.hTkDex, M.hLpDex, hTkOwn, hSig, hLpCtx, hLpCtxNz,
    hProgExec, hProgNe, hCtxOwn, M.hkByte ▸ M.hCtxSz,
    hExec ▸ hLd, hExec ▸ hLt, hExec ▸ hLl,
    fun mc' hLook hSzMc' => hMcPost mc' (hExec ▸ hLook) hSzMc',
    hPflIm, hId, hExec ▸ hLedger, hSol, hTm, hTd, hLm, hLd', hExT, hExL,
    fun j hj mkt hGet => ?_,
    fun key h0 h1 h3 h5 hRest => hExec ▸ twm_commit_frame (fullB S pid)
      (fun j hj hnd => by simpa only [fullB, Bool.not_eq_true'] using hnd)
      hLive M.hkByte M.hLenK hFrame key h0 h1 h3 h5 hRest⟩
  obtain ⟨h6j, mS, hMDex, hTrJ⟩ := hMkts j (M.hkByte.symm ▸ hj)
  have hM := twm_mkt_post (fullB S pid) hDexPre hDexPost mS (rb mS (show 6 + j ≠ 5 by omega)) hMDex hTrJ hGet
  rw [hExec]
  exact hM

theorem tradeWithMatcherRejectsUnsignedOrBadMatcher_proved :
    TradeWithMatcherRejectsUnsignedOrBadMatcher := by
  intro c pid dex takerPfl takerOwner lpPfl matcherProg matcherCtx rest sg ix hCpi ms pL0 S hPos hOp hBad
  refine coreFailWithCpi_of_no_ok fun sPost hRun => ?_
  have hH : Impl.tradeWithMatcherEntry ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () sPost := by
    have hR := dispatch_route_op_cpi (pid := pid) (hCpi := hCpi) S hPos
    rw [hOp] at hR
    exact hR.symm.trans hRun
  obtain ⟨_, hSig, hLpCtx, hLpCtxNz, hProgExec, hProgNe, hCtxOwn⟩ := twm_auth_of_run S hH
  rcases hBad with hNoSig | hBadCtx | hZeroCtx | hBadOwn | hNoExec | hSelf | hAlias
  · exact hNoSig hSig
  · exact hBadCtx hLpCtx
  · exact hLpCtxNz hZeroCtx
  · exact hBadOwn hCtxOwn
  · exact absurd (hNoExec.symm.trans hProgExec) (by decide)
  · exact hProgNe hSelf
  · obtain ⟨_, _, _, _, _, M⟩ := twm_mid_core S hH
    exact M.hNe13 hAlias


end Percolator.Core.Proofs
