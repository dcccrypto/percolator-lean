/-
  Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher — opcode 23 (`TradeWithMatcher`) of `WaveHandlers.trade`.
  Defines `quad`, `CallW`, `LoopW`, `SG`, `Owned`, `twmTail`, `fullB`, `offered`, `Mid`, `MatcherAuth`.
  Proves `call_rel`, `settle_rel`, `matcherStep`, `tail_rel`, `cpi_not_spl`, `twm_mid`,
  `tradeWithMatcher_both`, `tradeWithMatcher_auth_spec`.
-/
import Percolator.Verify.PromiseCoreWaveHandlersTradeCore
import Percolator.Verify.PromiseCoreMatcherFootprints

namespace Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Impl
open LeanSVM.Verify.DslTrailAndMatcher (checkMatcher checkMatcher_ok_iff withPrefixWithDup_ok
  invokeMatcher matcherMetas matcherInfos MatcherCpiSetup OutsideMatcherCtx matcherCpi_frame
  ResolvedSlotOk)
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersTrade Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.PromiseCoreMatcherFootprints
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Core.Kernels.Specs (BufRel DexOp DexBucketsRel InsRel)

/-! ### Settle loop -/
/-- The trade quad of market record `m` with the taker and LP portfolios. -/
abbrev quad (d tk lp m : Ptr) : Quad := ⟨d, m, fun b => cond b tk lp⟩

/-- Account bytes one settled offer on market `m` may write. -/
def CallW (d tk lp m x : Ptr) : Prop := SolventW m x ∨ Rec d 136 x ∨ Rec tk 976 x ∨ Rec lp 976 x

/-- Layout of the settle loop: every offered market record forms a trade quad with the dex and the two
    portfolios, distinct market records are disjoint, and the stack buffers `args < ctx < arr` are disjoint. -/
structure SG (d tk lp : Ptr) (M : Ptr → Prop) (ctx arr args : Ptr) : Prop where
  qf : ∀ m, M m → QF (quad d tk lp m)
  sep : ∀ m m', M m → M m' → m ≠ m' → spansDisjoint m Market.size m' Market.size
  st : args.toNat + 40 ≤ ctx.toNat ∧ ctx.toNat + 56 ≤ arr.toNat ∧ arr.toNat + 64 ≤ STACK_MEM_HI.toNat

section
variable {d tk lp : Ptr} {M : Ptr → Prop} {ctx arr args : Ptr}

/-- Every `CallW` byte lies in the record of `m`, the dex or a portfolio. -/
theorem callW_spans {m x : Ptr} (q : QF (quad d tk lp m)) (h : CallW d tk lp m x) :
    inSpan m Market.size x ∨ inSpan d Dex.size x ∨ inSpan tk PflOff.size x ∨ inSpan lp PflOff.size x := by
  simp only [CallW, SolventW, TxCpiFrameAuto.Rec.iff_sub] at h
  rcases h with h | h | h | h
  · exact .inl (rec_span (q.f true).vm (by decide) h.2.1)
  · exact .inr (.inl (rec_span (q.f true).vd (by decide) h))
  · exact .inr (.inr (.inl (rec_span (q.f true).vp (by decide) h)))
  · exact .inr (.inr (.inr (rec_span (q.f false).vp (by decide) h)))

private theorem callW_above {d tk lp m x : Ptr} (q : QF (quad d tk lp m)) (h : CallW d tk lp m x) :
    STACK_MEM_HI.toNat ≤ x.toNat :=
  (callW_spans q h).elim (fun w => Nat.le_trans (q.f true).vm.1 w.1) fun h =>
    h.elim (fun w => Nat.le_trans (q.f true).vd.1 w.1) fun h =>
      h.elim (fun w => Nat.le_trans (q.f true).vp.1 w.1) fun w => Nat.le_trans (q.f false).vp.1 w.1

/-- **One settled offer.** A `tradeCore` or `tradeNettedCore` call on offered market `m`, with the taker on
    either side, keeps the trade relation of every offered market and writes only `CallW` account bytes. -/
theorem call_rel (g : SG d tk lp M ctx arr args) {m : Ptr} (hm : M m) {c : Prop} [Decidable c] {a : Ptr}
    {u v : SvmState} (run : tradeCore d m (if c then tk else lp) (if c then lp else tk) a u = .ok () v ∨
      tradeNettedCore d m (if c then tk else lp) (if c then lp else tk) a u = .ok () v)
    (hr : 6400 ≤ u.stackSp.toNat) (hH : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    (∀ m', M m' → TR (quad d tk lp m') u v) ∧
      (∀ m', M m' → BufRel (Market.read u m') (Market.read v m')) ∧
      (∀ m', M m' → (Market.read u m').status ≠ STATUS_RESOLVED ∨ Market.read v m' = Market.read u m') ∧
      SymFrame (CallW d tk lp m) u v ∧ StackStep u v 6400 := by
  have q := g.qf m hm
  obtain ⟨fr, st⟩ : SymFrame (CallW d tk lp m) u v ∧ StackStep u v 6400 := run.elim
    (fun r => ⟨(tradeCore_foot (by omega) r).1.weaken fun _ => tradeW_swap,
      KernelSpecs.stackStep_mono (tradeCore_foot (by omega) r).2 (by decide)⟩)
    fun r => ⟨(tradeNettedCore_foot hr r).1.weaken fun _ => tradeW_swap, (tradeNettedCore_foot hr r).2⟩
  have tr : TR (quad d tk lp m) u v := by
    by_cases hc : c
    · simp only [hc, ↓reduceIte] at run
      exact run.elim (fun r => tradeCore_pres q true (by omega) hH r) fun r => tradeNettedCore_pres q hr hH r
    · simp only [hc, ↓reduceIte] at run
      exact run.elim (fun r => tradeCore_pres q false (by omega) hH r) fun r =>
        (tradeNettedCore_pres q.flip hr hH r).unflip
  have hLive : (Market.read u m).status ≠ STATUS_RESOLVED :=
    run.elim (fun r => tradeCore_live r) fun r => tradeNettedCore_live (q.f true).vm (by omega) hH r
  have eqOther {m'} (hm' : M m') (ne : m' ≠ m) : Market.read v m' = Market.read u m' := by
    have q' := g.qf m' hm'
    refine Market.read_eq_of_memStackOr (q'.f true).vm (fr.mem.to_memStackOr hH) fun _ hx hw => ?_
    rcases callW_spans q hw with h | h | h | h
    · exact not_inSpan_of_spansDisjoint (g.sep m' m hm' hm ne) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (q'.f true).dm) h hx
    · exact not_inSpan_of_spansDisjoint (q'.f true).mp h hx
    · exact not_inSpan_of_spansDisjoint (q'.f false).mp h hx
  exact ⟨fun m' hm' => if e : m' = m then e ▸ tr else tr.other (eqOther hm' e),
    fun m' hm' => if e : m' = m then e ▸ tr.dm.bufRel hLive else .ofEq (by rw [eqOther hm' e]),
    fun m' hm' => if e : m' = m then .inl (e ▸ hLive) else .inr (eqOther hm' e), fr, st⟩

private theorem stkBuf_tr {d tk lp m buf : Ptr} {sz : Nat} {u v : SvmState} (q : QF (quad d tk lp m))
    (hHi : buf.toNat + sz ≤ STACK_MEM_HI.toNat) (hSp : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (fr : SymFrame (inSpanNat buf sz) u v) :
    TR (quad d tk lp m) u v ∧ Market.read v m = Market.read u m :=
  ⟨(TA.ofStk q hSp fr fun (_ : Ptr) (hx : inSpanNat buf sz _) => Nat.lt_of_lt_of_le hx.2 hHi).toTR,
    Market.read_eq_of_memStackOr (q.f true).vm (fr.mem.to_memStackOr hSp) fun _ hx hw =>
      Nat.not_lt.mpr (Nat.le_trans (q.f true).vm.1 hx.1) (Nat.lt_of_lt_of_le hw.2 hHi)⟩

/-- Account bytes the settle loop may write: `CallW` of some offered market. -/
def LoopW (d tk lp : Ptr) (M : Ptr → Prop) (x : Ptr) : Prop := ∃ m, M m ∧ CallW d tk lp m x

/-- **Settle loop.** From a state whose `ctx` cells name the market array `arr`, the count `k ≤ 8` and the
    `args` buffer, and whose array entries `i..k` are cursors of offered markets, `settleMatcherOffersLoop`
    keeps the trade relation of every offered market, and at or above its entry stack pointer writes only
    `LoopW` account bytes and the `args` buffer. -/
theorem settle_rel {k : UInt64} (ctx i : UInt64) (s t : SvmState) (g : SG d tk lp M ctx arr args)
    (hr : 6400 * (8 - i.toNat) ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ args.toNat)
    (c8 : s.readU64 (ctx + 8) = arr) (c24 : s.readU64 (ctx + 24) = k) (c32 : s.readU64 (ctx + 32) = args)
    (hk : k ≤ MAX_LEGS) (ent : ∀ j, i ≤ j → j < k → M (AccountView.dataPtr (s.readU64 (arr + j * 8))))
    (h : settleMatcherOffersLoop d tk lp ctx i s = .ok () t) :
    (∀ m, M m → TR (quad d tk lp m) s t) ∧ (∀ m, M m → BufRel (Market.read s m) (Market.read t m)) ∧
      SymFrame (fun x => LoopW d tk lp M x ∨ inSpanNat args 40 x) s t ∧ StackStep s t (6400 * (8 - i.toNat)) := by
  rw [settleMatcherOffersLoop] at h
  svm_symexec +split h using [validateMatcherLeg]
  all_goals first
    | exact (show t = s from by assumption) ▸
        ⟨fun _ _ => .refl, fun _ _ => .refl, SymFrame.refl _ _, StackStep.refl _ _⟩
    | skip
  all_goals
    have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
    have e := Specs.succ_toNat i8
    have gs := g.st
    have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hm := ent i (UInt64.le_refl _) (c24 ▸ hc_1)
    rw [c32] at hframe
    rw [c8, c32] at h
    obtain ⟨_, v, hT, h⟩ := (bind_ok_iff ..).mp h
    simp only [StackStep] at hstack
    have pre : SymFrame (inSpanNat args 40) s _ := hframe.weaken fun x hx => by
      have := x.toNat_lt
      simp (disch := decide) only [wspan_off, UInt64.toNat_sub, UInt64.reduceToNat] at hx
      exact ⟨by omega, by omega⟩
    obtain ⟨rel, bufR, liveOrEq, fr, st⟩ := call_rel g hm
      (by with_reducible first | exact .inl hT | exact .inr hT) (by omega) (by omega)
    simp only [StackStep] at st
    have step : SymFrame (fun x => LoopW d tk lp M x ∨ inSpanNat args 40 x) s v :=
      (pre.trans fr).weaken fun _ hx => hx.elim .inr fun h => .inl ⟨_, hm, h⟩
    have keep (p : Ptr) (lo : args.toNat + 40 ≤ p.toNat) (up : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
        v.readU64 p = s.readU64 p :=
      step.readU64_preserved (by omega) (by omega) fun _ hx hw => by
        have : (8 : UInt64).toNat = 8 := rfl
        have ⟨_, _⟩ := hx
        exact hw.elim (fun ⟨_, hm', hw⟩ => absurd (callW_above (g.qf _ hm') hw) (by omega))
          fun hw => absurd hw.2 (by omega)
    obtain ⟨a8, a24, a32, -⟩ := ctx_cells (ctx := ctx) (by omega)
    obtain ⟨R, BR, F, S⟩ := settle_rel ctx (i + 1) v t g (by omega) (by omega)
      ((keep _ (by omega) (by omega)).trans c8) ((keep _ (by omega) (by omega)).trans c24)
      ((keep _ (by omega) (by omega)).trans c32) hk (fun j lo hj => by
        have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) (UInt64.le_iff_toNat_le.mp hk)
        have ja := cell_toNat (arr := arr) j8 (by omega)
        rw [keep _ (by omega) (by omega)]
        exact ent j (UInt64.le_iff_toNat_le.mpr (by
          have := UInt64.le_iff_toNat_le.mp lo
          omega)) hj) h
    have preT (m' : Ptr) (hm' : M m') := stkBuf_tr (g.qf m' hm') (by omega) (by omega) pre
    refine ⟨fun m hm => ((preT m hm).1.trans (rel m hm)).trans (R m hm),
      fun m hm => (liveOrEq m hm).elim
        (fun hNs => ((preT m hm).2 ▸ bufR m hm).transLive (BR m hm)
          (mt (R m hm).dm.ins.st.mp (mt (rel m hm).dm.ins.st.mp hNs)))
        fun eq => (eq.trans (preT m hm).2) ▸ BR m hm,
      (step.trans F).weaken fun _ hx => hx.elim id id, by
        simp only [StackStep] at S ⊢
        omega⟩
termination_by 8 - i.toNat
decreasing_by
  all_goals omega
end

/-! ### Commit lift -/
section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n} {sPost : SvmState}

/-- A non-duplicate writable slot holding a program-owned account of a checked size and magic. -/
structure Owned (b : TxSlotBundle c metas signers ix w.progId n) (i : Fin n) (size : UInt64) (magic : UInt32) :
    Prop where
  nd : b.nonDup i = true
  wr : metaIsWritable metas (b.key i) = true
  old : c.accts (b.key i) = some (b.acct i)
  is : (b.acct i).owner = w.progId ∧ (b.acct i).data.size = size.toNat ∧ byteArrayReadU32 (b.acct i).data 0 = magic
  valid : SpanValid (b.dataPtr i.val) size

/-- `Owned` from the handler's checks, read in any state that agrees with the serialized state on the slot's
    header and magic. -/
theorem Owned.of_checks {i : Fin n} {size : UInt64} {magic : UInt32} {u : SvmState} (nd : b.nonDup i = true)
    (fit : 4 ≤ size.toNat) (same : ∀ x : Ptr, inSpanNat (b.slotPtr i.val) 92 x → u.mem x = b.sPre.mem x)
    (wr : u.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) (own : accOwner u (b.slotPtr i.val) = w.progId)
    (len : u.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size) (mag : u.readU32 (b.dataPtr i.val) = magic) :
    Owned b i size magic := by
  obtain ⟨a, old, facts⟩ := b.unpack_owned_magic_slot_of_agree nd fit same own len mag
  obtain rfl := AgaveAuto.acctOrEmpty_eq_of_lookup old
  have hI := b.slot_info nd
  have : ABI.accIsWritableOffset.toNat = 2 := rfl
  have e := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accIsWritableOffset) (by omega)
  exact ⟨nd, hI.2.2.2.2.2.2.2.2.1.mp fun h => wr ((same _ ⟨by omega, by omega⟩).trans h), old,
    ⟨facts.1, facts.2.1, facts.2.2.1⟩, facts.2.2.2⟩

/-- Byte equality on the whole data of an owned slot restricts to its checked record. -/
theorem Owned.unch {i : Fin n} {sz : UInt64} {mg : UInt32} (x : Owned b i sz mg) {s1 s2 : SvmState}
    (h : AccMemUnchanged s1 s2 (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) :
    AccMemUnchanged s1 s2 (b.dataPtr i.val) sz := by
  rwa [x.is.2.1, UInt64.ofNat_toNat] at h

/-- The data records of two distinct owned slots are disjoint. -/
theorem Owned.disj {i j : Fin n} {si sj : UInt64} {mi mj : UInt32} (x : Owned b i si mi) (y : Owned b j sj mj)
    (ne : i ≠ j) : spansDisjoint (b.dataPtr i.val) si (b.dataPtr j.val) sj :=
  b.lift_disj_data ne x.nd y.nd (Nat.le_of_eq x.is.2.1.symm) (Nat.le_of_eq y.is.2.1.symm)

/-- Owned dex, portfolio and market slots at distinct indices form a trade quad. -/
theorem Owned.quad {iD iT iL im : Fin n} (dex : Owned b iD Dex.size MAGIC_DEX)
    (tk : Owned b iT PflOff.size MAGIC_PORTFOLIO) (lp : Owned b iL PflOff.size MAGIC_PORTFOLIO)
    (mk : Owned b im Market.size MAGIC_MARKET) (dT : iD ≠ iT) (dL : iD ≠ iL) (dM : iD ≠ im) (mT : im ≠ iT)
    (mL : im ≠ iL) (tL : iT ≠ iL) :
    QF (quad (b.dataPtr iD.val) (b.dataPtr iT.val) (b.dataPtr iL.val) (b.dataPtr im.val)) :=
  ⟨Bool.rec ⟨dex.valid, mk.valid, lp.valid, dex.disj mk dM, dex.disj lp dL, mk.disj lp mL⟩
    ⟨dex.valid, mk.valid, tk.valid, dex.disj mk dM, dex.disj tk dT, mk.disj tk mT⟩,
    Bool.rec (lp.disj tk tL.symm) (tk.disj lp tL)⟩

/-- **Commit lift for opcode 23.** The run writes the matcher-context slot `iC` (any byte of it) and the data of
    the dex slot `iD`, the portfolio slots `iT`, `iL` and the market slots `mk`. If every offered market
    satisfies the trade relation against the serialized pre-state, the context account is neither the vault
    token account nor program-owned, and after the run it is too short for or lacks the magic of a `Market` or
    portfolio, then the committed chain satisfies `StepFacts`. -/
theorem matcherStep (hInv : w.Inv c) (funded : ExitViewAuto.ExistingFunded c metas)
    {iD iT iL iC : Fin n} {mk : Fin n → Prop} {dirty : List Nat}
    (dex : Owned b iD Dex.size MAGIC_DEX) (tk : Owned b iT PflOff.size MAGIC_PORTFOLIO)
    (lp : Owned b iL PflOff.size MAGIC_PORTFOLIO) (mkts : ∀ im, mk im → Owned b im Market.size MAGIC_MARKET)
    {i0 : Fin n} (h0 : mk i0) {ok : DexOp → Prop} (hOk : ∀ k, trOk k → ok k)
    (rel : ∀ im, mk im → TR (quad (b.dataPtr iD.val) (b.dataPtr iT.val) (b.dataPtr iL.val) (b.dataPtr im.val))
      b.sPre sPost)
    (hBuf : ∀ im, mk im → BufRel (Market.read b.sPre (b.dataPtr im.val)) (Market.read sPost (b.dataPtr im.val)))
    (mem : MemStackOr b.sPre sPost fun x => b.inDirtySlots [iC.val] x ∨ b.inDirtyDataSlots dirty x)
    (hData : ∀ i : Fin n, i.val ∈ dirty → i = iD ∨ i = iT ∨ i = iL ∨ mk i) (ctxKey : b.key iC ≠ w.vaultKey)
    {oa : ChainAcct} (ctxOld : c.accts (b.key iC) = some oa) (ctxOwn : oa.owner ≠ w.progId)
    (ctxPost : ∀ a', (commitTx c metas signers sPost).accts (b.key iC) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET) :
    StepBoth (DexBucketsRel ok) InsRel w (keptOf true true true) .tradeWithMatcher c
      (commitTx c metas signers sPost) := by
  have rb {i : Fin n} {sz : UInt64} {mg : UInt32} (x : Owned b i sz mg) :=
    (TxCommitFrame.readback_of_header ⟨x.nd, x.wr⟩ (funded.slot x.wr x.old) (hdr_keep mem x.nd fun hi => ctxOwn (by
      have e : i = iC := Fin.ext (List.mem_singleton.mp hi)
      exact (congrArg ChainAcct.owner (Option.some.inj (ctxOld.symm.trans (e ▸ x.old)))).trans x.is.1))).1
  refine commit_slots (fun _ => .refl) hInv dex.nd dex.old dex.is (rb dex) ((rel i0 h0).dm.mono hOk)
    (funded.mixedCreditFrame mem ?_ ?_)
  · intro i hi
    rw [show i = iC from Fin.ext (List.mem_singleton.mp hi)]
    have bad {sz : Nat} {mg : UInt32} {a} (ha : (commitTx c metas signers sPost).accts (b.key iC) = some a)
        (hSz : a.data.size = sz) (hMg : byteArrayReadU32 a.data 0 = mg) (ne1 : ¬ sz < 4) (ne2 : MAGIC_MRET ≠ mg) :
        False := (ctxPost _ ha).elim (fun lt => ne1 (hSz ▸ lt)) fun g => ne2 (g.symm.trans hMg)
    have foreign {a : ChainAcct} (ha : c.accts (b.key iC) = some a) : a.owner ≠ w.progId :=
      Option.some.inj (ctxOld.symm.trans ha) ▸ ctxOwn
    refine .inr ⟨⟨fun _ ha hm _ => (bad ha hm.2.1 hm.2.2 (by decide) (by decide)).elim,
      fun _ ha hp _ => (bad ha hp.2.1 hp.2.2 (by decide) (by decide)).elim,
      fun _ _ ha hm _ => (foreign ha hm.1).elim,
      fun _ _ ha hr => (foreign ha hr.1).elim,
      fun _ _ ha hm => (foreign ha hm.1).elim⟩, fun h => (h.2.2.2 rfl).elim, ?_⟩
    exact fun _ ha => ⟨fun eq => (ctxKey eq).elim, fun d => (foreign ha d.1).elim, fun m => (foreign ha m.1).elim⟩
  · intro i hi
    rcases hData i hi with rfl | rfl | rfl | mk
    · exact .inl rfl
    · exact .inr (.portfolio hInv tk.nd tk.old tk.is (rb tk) ((rel i0 h0).pp true))
    · exact .inr (.portfolio hInv lp.nd lp.old lp.is (rb lp) ((rel i0 h0).pp false))
    · have x := mkts i mk
      exact .inr (.market hInv x.nd x.old x.is (rb x) (rel i mk).dm (rel i mk).dm.ins (hBuf i mk))
end Commit

/-! ### After the matcher CPI -/
/-- The post-CPI tail of `handleTradeWithMatcher`: header check, the two stack buffers, the settle loop. -/
def twmTail (d tk lp mc seq pidPtr ixPtr after trail ctxBuf mktArr k : UInt64) : SolanaM Unit := do
  validateMatcherHeader mc seq
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pidPtr
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 k
  storeU64 freshCtx 24 after
  storeU64 freshCtx 32 trail
  let argsBuf ← stackAlloc 40
  storeU64 argsBuf 32 freshCtx
  storeU64 ctxBuf 0 ixPtr
  storeU64 ctxBuf 8 mktArr
  storeU64 ctxBuf 16 mc
  storeU64 ctxBuf 24 k
  storeU64 ctxBuf 32 argsBuf
  settleMatcherOffersLoop d tk lp ctxBuf 0

/-- **Post-CPI tail of opcode 23.** From a state whose market array holds cursors of offered markets, the header
    check, the two stack buffers and the settle loop keep the trade relation of every offered market, change
    account memory only inside `LoopW`, and the matcher context held the return magic when the tail started. -/
theorem tail_rel {d tk lp mc seq pidPtr ixPtr after trail ctxBuf mktArr k : UInt64} {M : Ptr → Prop}
    {sC post : SvmState} (qf : ∀ m, M m → QF (quad d tk lp m))
    (sep : ∀ m m', M m → M m' → m ≠ m' → spansDisjoint m Market.size m' Market.size)
    (hrC : 60000 ≤ sC.stackSp.toNat) (hc : sC.stackSp.toNat ≤ ctxBuf.toNat)
    (g1 : ctxBuf.toNat + 56 ≤ mktArr.toNat) (g3 : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) (hk : k ≤ MAX_LEGS)
    (ent : ∀ j, j < k → M (AccountView.dataPtr (sC.readU64 (mktArr + j * 8))))
    (run : twmTail d tk lp mc seq pidPtr ixPtr after trail ctxBuf mktArr k sC = .ok () post) :
    (∀ m, M m → TR (quad d tk lp m) sC post) ∧ (∀ m, M m → BufRel (Market.read sC m) (Market.read post m)) ∧
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ LoopW d tk lp M x → post.mem x = sC.mem x) ∧
      sC.readU32 (mc + Percolator.MatcherRetHeader.magicOff) = Percolator.MAGIC_MRET := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hk
  unfold twmTail at run
  svm_symexec run using [validateMatcherHeader]
  have a1 : argsBuf.toNat + 80 = sC.stackSp.toNat := by svm_frame_arith
  have sp13 : sC₁₃.stackSp.toNat = argsBuf.toNat := by svm_frame_arith
  have d8 : sC₁₃.readU64 (ctxBuf + 8) = mktArr := by svm_frame_close
  have d24 : sC₁₃.readU64 (ctxBuf + 24) = k := by svm_frame_close
  have d32 : sC₁₃.readU64 (ctxBuf + 32) = argsBuf := by svm_frame_close
  have fT : SymFrame (inSpanNat ctxBuf 40) sC sC₁₃ := hframe.weaken_below (by
    foot_sub [UInt64.toNat_sub _ freshCtx, UInt64.toNat_sub _ argsBuf, UInt64.toNat_sub _ ctxBuf, inSpanNat])
  obtain ⟨R, BR, fS, -⟩ := settle_rel ctxBuf 0 sC₁₃ post (arr := mktArr) (args := argsBuf) (k := k)
    ⟨qf, sep, by omega, by omega, by omega⟩ (by omega) (by omega) d8 d24 d32 hk (fun j _ hj => by
      have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
      have ja := cell_toNat (arr := mktArr) j8 (by omega)
      rw [fT.readU64_preserved (by omega) (by omega) fun _ hx hw => by
        have : (8 : UInt64).toNat = 8 := rfl
        have ⟨_, _⟩ := hx
        exact Nat.not_lt.mpr (by omega) hw.2]
      exact ent j hj) run
  have eqT (m : Ptr) (hm : M m) := stkBuf_tr (qf m hm) (by omega) (by omega) fT
  refine ⟨fun m hm => (eqT m hm).1.trans (R m hm), fun m hm => (eqT m hm).2 ▸ BR m hm,
    fun _ lo hx => (fS.mem _ fun h => h.elim (by omega) fun h => h.elim hx fun w => absurd w.2 (by omega)).trans
      (fT.mem _ fun h => h.elim (by omega) fun w => absurd w.2 (by omega)), hreq.1.1⟩

/-- The packed request length of a matcher CPI is positive. -/
theorem packedLen_pos {k tag : UInt64} (hk : k.toNat ≤ 8) (hT : tag.toNat < 2 ^ 8) :
    1 ≤ ((((32 + k * 48) <<< 8) ||| tag) >>> 8).toNat := by
  have hz : tag >>> 8 = 0 := UInt64.toNat_inj.mp (by svm_u64_arith)
  rw [UInt64.shiftRight_or, hz, UInt64.or_zero]
  svm_u64_arith

/-! ### `#128` DSL Bridge Lemmas for `Percolator.Core.Impl.tradeWithMatcherEntry` -/

theorem checkDistinctMarketIdDsl_eq (mktArr : Ptr) (mid j count : UInt64) :
    checkDistinctMarketIdDsl mktArr mid j count = checkDistinctMarketIdLoop mktArr mid j count := by
  have hAux : ∀ n (j : UInt64), count.toNat - j.toNat = n →
      checkDistinctMarketIdDsl mktArr mid j count = checkDistinctMarketIdLoop mktArr mid j count := by
    intro n
    induction n with
    | zero =>
      intro j hn
      have hge : ¬ j < count := fun hlt => by
        have := UInt64.lt_iff_toNat_lt.mp hlt
        omega
      rw [checkDistinctMarketIdDsl, checkDistinctMarketIdLoop, dite_eq_right hge, dite_eq_right hge]
    | succ n ih =>
      intro j hn
      have hlt : j < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
      rw [checkDistinctMarketIdDsl, checkDistinctMarketIdLoop, dite_eq_left hlt, dite_eq_left hlt]
      have hNext : count.toNat - (j + 1).toNat = n := by
        have := UInt64.lt_iff_toNat_lt.mp hlt
        have := count.toNat_lt
        have : (1 : UInt64).toNat = 1 := rfl
        have := u64_add_toNat_noWrap (a := j) (b := 1) (by omega)
        omega
      simp only [ih (j + 1) hNext]
  exact hAux (count.toNat - j.toNat) j rfl

theorem prepOffersLoopDsl_eq (curMkt ctxBuf i : UInt64) :
    prepOffersLoopDsl curMkt ctxBuf i = prepMatcherOffersLoop curMkt ctxBuf i := by
  have hAux : ∀ n (curMkt i : UInt64), MAX_LEGS.toNat - i.toNat = n →
      prepOffersLoopDsl curMkt ctxBuf i = prepMatcherOffersLoop curMkt ctxBuf i := by
    intro n
    induction n with
    | zero =>
      intro curMkt i hn
      have hge : ¬ i < MAX_LEGS := fun hlt => by
        have := UInt64.lt_iff_toNat_lt.mp hlt
        omega
      rw [prepOffersLoopDsl, prepMatcherOffersLoop, dite_eq_right hge, dite_eq_right hge]
    | succ n ih =>
      intro curMkt i hn
      have hlt : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
      rw [prepOffersLoopDsl, prepMatcherOffersLoop, dite_eq_left hlt, dite_eq_left hlt]
      have hNext : MAX_LEGS.toNat - (i + 1).toNat = n := by
        have := UInt64.lt_iff_toNat_lt.mp hlt
        have : MAX_LEGS.toNat = 8 := rfl
        have : (1 : UInt64).toNat = 1 := rfl
        have := u64_add_toNat_noWrap (a := i) (b := 1) (by omega)
        omega
      simp only [checkDistinctMarketIdDsl_eq, ih _ (i + 1) hNext]
  exact hAux (MAX_LEGS.toNat - i.toNat) curMkt i rfl

theorem validateMatcherHeaderDsl_eq : validateMatcherHeaderDsl = validateMatcherHeader := rfl

theorem validateMatcherLegDsl_eq : validateMatcherLegDsl = validateMatcherLeg := by
  funext legRetPtr maxQty limitPrice takerIsBuying s
  unfold validateMatcherLegDsl validateMatcherLeg validateMatcherQuoteRun
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require, loadU64]
  cases rawLoadU64 (legRetPtr + 0) s with
  | err _ _ => rfl
  | ok execPrice s1 =>
    dsimp only
    cases rawLoadU64 (legRetPtr + 8) s1 with
    | err _ _ => rfl
    | ok fillQty s2 =>
      dsimp only
      by_cases h1 :
          (decide (execPrice > 0) && decide (execPrice ≤ MAX_PRICE) &&
            decide (fillQty > 0) && decide (fillQty ≤ maxQty)) = true
      · simp only [h1, ↓reduceIte, SolanaM.pure]
        by_cases h2 : (limitPrice != 0) = true
        · simp only [h2, ↓reduceIte]
          by_cases h3 : (takerIsBuying != 0) = true
          · simp only [h3, ↓reduceIte]
            by_cases h4 : decide (execPrice ≤ limitPrice) = true
            · simp only [h4, ↓reduceIte, SolanaM.bind, SolanaM.pure]
            · simp only [h4, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.fail]
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : decide (execPrice ≥ limitPrice) = true
            · simp only [h4, ↓reduceIte, SolanaM.bind, SolanaM.pure]
            · simp only [h4, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.fail]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, SolanaM.pure]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]

theorem settleOffersLoopDsl_eq (dData takerData lpData ctxBuf i : UInt64) :
    settleOffersLoopDsl dData takerData lpData ctxBuf i =
      settleMatcherOffersLoop dData takerData lpData ctxBuf i := by
  have hAux : ∀ n (i : UInt64), MAX_LEGS.toNat - i.toNat = n →
      settleOffersLoopDsl dData takerData lpData ctxBuf i =
        settleMatcherOffersLoop dData takerData lpData ctxBuf i := by
    intro n
    induction n with
    | zero =>
      intro i hn
      have hge : ¬ i < MAX_LEGS := fun hlt => by
        have := UInt64.lt_iff_toNat_lt.mp hlt
        omega
      rw [settleOffersLoopDsl, settleMatcherOffersLoop, dite_eq_right hge, dite_eq_right hge]
    | succ n ih =>
      intro i hn
      have hlt : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
      rw [settleOffersLoopDsl, settleMatcherOffersLoop, dite_eq_left hlt, dite_eq_left hlt]
      have hNext : MAX_LEGS.toNat - (i + 1).toNat = n := by
        have := UInt64.lt_iff_toNat_lt.mp hlt
        have : MAX_LEGS.toNat = 8 := rfl
        have : (1 : UInt64).toNat = 1 := rfl
        have := u64_add_toNat_noWrap (a := i) (b := 1) (by omega)
        omega
      simp only [validateMatcherLegDsl_eq, ih (i + 1) hNext]
  exact hAux (MAX_LEGS.toNat - i.toNat) i rfl

private theorem checkMatcher_ok_step (matcherProg matcherCtx : AccountView) (pid err : Ptr)
    (s s' : SvmState) (h : checkMatcher matcherProg matcherCtx pid err s = .ok () s') :
    SymFrame (fun _ => False) s s' ∧ StackStep s s' 0 ∧ s' = s ∧
      s.readU8 (matcherProg + ABI.accIsExecutableOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s pid ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) := by
  obtain ⟨rfl, h1, h2, h3⟩ := (checkMatcher_ok_iff matcherProg matcherCtx pid err s s').mp h
  exact ⟨⟨fun _ _ => rfl, Nat.le_refl _, rfl⟩, by simp [StackStep], rfl, h1, h2, h3⟩

theorem invokeMatcher1Dsl_eq_dsl (prog ctx req len : Ptr) :
    invokeMatcher1Dsl prog ctx req len = invokeMatcher 112 prog ctx [] { ptr := req, len := len } := rfl

theorem invokeMatcher3Dsl_eq_dsl (prog ctx extra lp req len : Ptr) :
    invokeMatcher3Dsl prog ctx extra lp req len =
      invokeMatcher 256 prog ctx [extra, lp] { ptr := req, len := len } := rfl

open LeanSVM.Verify.CpiInvokeAuto in
theorem invokeMatcher_not_spl {pid : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi)
    {reserve : UInt64} {prog ctx : AccountView} {roAccs : List AccountView} {req len : UInt64} {u t : SvmState}
    (hHdl : u.cpiHandler = hCpi) (hAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hFit : 40 + 16 * (matcherMetas ctx roAccs).length + 56 * (matcherInfos ctx roAccs).length ≤ reserve.toNat)
    (hRoom : StackRoom u reserve.toNat)
    (hHdrs : ∀ a ∈ matcherInfos ctx roAccs, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (reqLo : u.stackSp.toNat ≤ req.toNat) (tag : u.mem req = 2) (hLen : 1 ≤ len.toNat)
    (keyLo : u.stackSp.toNat ≤ prog.keyPtr.toNat) (keyNw : prog.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (run : invokeMatcher reserve prog ctx roAccs ⟨req, len⟩ u = .ok () t) :
    readPubkey u prog.keyPtr ≠ splTokenProgId := fun spl => by
  obtain ⟨v, _, wire, res, _⟩ := CpiInvokeAuto.invokeSigned_spec hAl hFit hRoom hHdrs run
  have hSuc := res.success
  generalize hinv :
    (callArgs (u.stackSp - reserve) (matcherMetas ctx roAccs) (matcherInfos ctx roAccs) 0 0).inv v = inv at hSuc
  have token := (isSplTokenV1Inv_iff_readPubkey v inv).mpr ((congrArg (readPubkey v) (hinv ▸ wire.programPtr)).trans
    ((readPubkey_eq_of_memEqRange keyNw fun x hx => wire.above x (Nat.le_trans keyLo hx.1)).trans spl))
  have policy := hPol.1 v.mem inv (Or.inl token)
  rw [← hHdl, ← wire.handler, hSuc] at policy
  obtain ⟨w0, w1, w2, w3⟩ := token
  have positive : ¬ inv.dataLen < 1 :=
    fun lt => Nat.not_lt.mpr hLen (UInt64.lt_iff_toNat_lt.mp ((hinv ▸ wire.dataLen) ▸ lt))
  have opcode : v.mem inv.dataPtr = 2 := (hinv ▸ wire.dataPtr) ▸ (wire.above req reqLo).trans tag
  unfold defaultCpiHandler at policy
  split at policy
  · cases policy
  · simp (config := { decide := true }) only [w0, w1, w2, w3, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1,
      CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3, positive, opcode, Prod.mk.injEq, false_and, ↓reduceIte] at policy

private theorem memAllZero_false_of_nonzero {mem : UInt64 → UInt8} :
    ∀ (j n : Nat) (p : UInt64), j < n → mem (p + UInt64.ofNat j) ≠ 0 →
      memAllZero mem p n = false
  | 0, 0, _, h, _ => nomatch h
  | 0, _ + 1, p, _, hne => by
    unfold memAllZero
    have h0 : p + UInt64.ofNat 0 = p := UInt64.add_zero p
    rw [h0] at hne
    simp [hne]
  | j + 1, 0, _, h, _ => nomatch h
  | j + 1, n + 1, p, hj, hne => by
    unfold memAllZero
    have hStep : p + 1 + UInt64.ofNat j = p + UInt64.ofNat (j + 1) := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_assoc, Nat.add_comm]
    rw [memAllZero_false_of_nonzero j n (p + 1) (Nat.lt_of_succ_lt_succ hj) (hStep.symm ▸ hne)]
    simp

private theorem roMetas_none_writable' (mem : Ptr → UInt8) (kp : Ptr) : ∀ (l : List AccountView),
    (expectedCpiMetasList (l.map fun a => (a, (0 : UInt8), (0 : UInt8)))).any
      (fun m => m.isWritable && memEq32 mem kp m.pubkeyPtr) = false
  | [] => rfl
  | _ :: tl => by
    simpa [expectedCpiMetasList, expectedCpiMeta] using roMetas_none_writable' mem kp tl

private theorem roMetas_none_signer' (mem : Ptr → UInt8) (kp : Ptr) : ∀ (l : List AccountView),
    (expectedCpiMetasList (l.map fun a => (a, (0 : UInt8), (0 : UInt8)))).any
      (fun m => m.isSigner && memEq32 mem kp m.pubkeyPtr) = false
  | [] => rfl
  | _ :: tl => by
    simpa [expectedCpiMetasList, expectedCpiMeta] using roMetas_none_signer' mem kp tl

private theorem infos_mem_keyPtr' (s : SvmState) (info : CpiAccountInfo) : ∀ (p : Ptr) (l : List AccountView),
    info ∈ expectedCpiInfosList s p l → ∃ a ∈ l, info.keyPtr = AccountView.keyPtr a
  | _, [], h => nomatch h
  | p, hd :: tl, h => (List.mem_cons.mp h).elim (fun hEq => ⟨hd, List.mem_cons_self, hEq ▸ rfl⟩)
      fun hTl => let ⟨a, ha, hK⟩ := infos_mem_keyPtr' s info (p + 56) tl hTl
        ⟨a, List.mem_cons_of_mem _ ha, hK⟩

private theorem memReadU32_ne_of_lowByte {mem : UInt64 → UInt8} {p : UInt64} (h : mem p = 2) :
    memReadU32 mem p ≠ 1 ∧ memReadU32 mem p ≠ 8 := by
  have hBit : (memReadU32 mem p).toBitVec.getLsbD 1 = true := by
    unfold memReadU32
    rw [h]
    simp [UInt32.toBitVec_or]
  exact ⟨fun e => by
      rw [e] at hBit
      exact absurd hBit (by decide),
    fun e => by
      rw [e] at hBit
      exact absurd hBit (by decide)⟩

open LeanSVM.Verify.CpiInvokeAuto in
/-- Non-Agave matcher-CPI hypothesis (`MatcherCtxZeroAtExit`): if a foreign callee
    (`¬ isSplTokenV1Inv`, `¬ isSystemProgInv`, `¬ isProgInv progId`) mutates a writable
    callee-owned account's owner, then the account's data is still all-zero at CPI exit.
    **Agave note:** Real Agave `assign` rejects accounts with any nonzero data byte and prevents
    the old owner from writing post-`assign`, but does NOT rule out a callee reassigning a zeroed
    account and then CPI-ing the new owner to write nonzero bytes before returning. Hence
    `MatcherCtxZeroAtExit` is an extra matcher-CPI assumption beyond `CpiPolicyAgave` (needed only
    when pre-state `matcherCtx` is all-zero, whereas when pre-state `matcherCtx` has at least one
    nonzero byte, the pinned `CpiPolicyAgave` model alone suffices). Vacuously satisfied by
    `defaultCpiHandler`. -/
def MatcherCtxZeroAtExit (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  ∀ mem mem' inv,
    ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv → ¬ isProgInv progId mem inv →
    h mem inv = (0, mem') →
    ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      (∃ x, inSpan info.ownerPtr 32 x ∧ mem' x ≠ mem x) →
      ∀ j, j < info.dataLen.toNat → mem' (info.dataPtr + UInt64.ofNat j) = 0

/-- `defaultCpiHandler` satisfies `MatcherCtxZeroAtExit` vacuously (it rejects non-SPL/non-System). -/
theorem matcherCtxZeroAtExit_default (progId : Pubkey) :
    MatcherCtxZeroAtExit progId defaultCpiHandler := by
  intro mem mem' inv hNotSpl hNotSys _ hOk
  unfold defaultCpiHandler at hOk
  split at hOk
  · cases hOk
  · dsimp only at hOk
    have hSysF : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
        memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
      cases h : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0)
      · rfl
      · exact absurd h hNotSys
    have hSplF : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
        memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
        memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
        memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false := by
      cases h : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
          memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
          memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
          memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3)
      · rfl
      · exact absurd (by simpa [isSplTokenV1Inv, isProgInv, splTokenProgId, Bool.and_eq_true, and_assoc] using h)
          hNotSpl
    simp only [hSysF, hSplF, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk

open LeanSVM.Verify.CpiInvokeAuto in
/-- **Matcher CPI preserves `ctx.ownerPtr`** under `CpiPolicyAgave` whenever EITHER (a) pre-state
    `ctx` has a nonzero data byte, OR (b) `MatcherCtxZeroAtExit` holds and post-CPI `ctx` has one
    (e.g. `MAGIC_MRET`). Model note: (a) rests on pinned `CpiPolicyAgave` (`ChainExt.lean:684`,
    `memAllZero` on CPI-entry memory). Real Agave checks zeroed data at `assign` time, so (a) is a
    model-level guarantee, not an unconditional real-Agave runtime rule. -/
theorem invokeMatcher_owner_kept {pid : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi)
    {reserve : UInt64} {prog ctx : AccountView} {roAccs : List AccountView} {req len : UInt64} {u t : SvmState}
    (hHdl : u.cpiHandler = hCpi) (hSetup : MatcherCpiSetup u reserve ctx roAccs)
    (reqLo : u.stackSp.toNat ≤ req.toNat) (tag : u.mem req = 2) (hLen : 1 ≤ len.toNat)
    (keyLo : u.stackSp.toNat ≤ prog.keyPtr.toNat) (keyNw : prog.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hNePid : readPubkey u prog.keyPtr ≠ pid) (hCtxLt : ctx.toNat + 88 < 2 ^ 64)
    (hDlenNw : (AccountView.dataPtr ctx).toNat + (u.readU64 (ctx + ABI.accDataLenOffset)).toNat + 10240 ≤ 2 ^ 64)
    (hKeepOwn :
      (∃ j, j < (u.readU64 (ctx + ABI.accDataLenOffset)).toNat ∧
        u.mem (AccountView.dataPtr ctx + UInt64.ofNat j) ≠ 0) ∨
      (MatcherCtxZeroAtExit pid hCpi ∧
        ∃ j, j < (u.readU64 (ctx + ABI.accDataLenOffset)).toNat ∧
          t.mem (AccountView.dataPtr ctx + UInt64.ofNat j) ≠ 0))
    (run : invokeMatcher reserve prog ctx roAccs ⟨req, len⟩ u = .ok () t) :
    AccMemUnchanged u t (AccountView.ownerPtr ctx) 32 := by
  have ⟨hAl, hFit, hRoom, hHdrs, hRoDistinct⟩ := hSetup
  obtain ⟨v, _, wire, res, _⟩ := CpiInvokeAuto.invokeSigned_spec hAl hFit hRoom hHdrs run
  have hSuc := res.success
  generalize hinv :
    (callArgs (u.stackSp - reserve) (matcherMetas ctx roAccs) (matcherInfos ctx roAccs) 0 0).inv v = inv at hSuc
  have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hCtxH := hHdrs ctx List.mem_cons_self
  have hSpLo := hRoom.1
  have hSpHi := hRoom.2
  have hSpLt := u.stackSp.toNat_lt
  have hNotSpl : ¬ isSplTokenV1Inv v.mem inv := fun hSpl =>
    invokeMatcher_not_spl hPol hHdl hAl hFit hRoom hHdrs reqLo tag hLen keyLo keyNw run
      ((readPubkey_eq_of_memEqRange keyNw fun x hx => (wire.above x (Nat.le_trans keyLo hx.1)).symm).trans
        ((congrArg (readPubkey v) (hinv ▸ wire.programPtr).symm).trans
          ((isSplTokenV1Inv_iff_readPubkey v inv).mp hSpl)))
  have hNotProg : ¬ isProgInv pid v.mem inv := fun hPr =>
    hNePid ((readPubkey_eq_of_memEqRange keyNw fun x hx => (wire.above x (Nat.le_trans keyLo hx.1)).symm).trans
      ((congrArg (readPubkey v) (hinv ▸ wire.programPtr).symm).trans
        ((isProgInv_iff_readPubkey pid v inv).mp hPr)))
  have hNotSys : ¬ isSystemProgInv v.mem inv := fun hSys => by
    have hPolSys := hPol.1 v.mem inv (Or.inr hSys)
    rw [← hHdl, ← wire.handler, hSuc] at hPolSys
    have hOpByte : v.mem inv.dataPtr = 2 := (hinv ▸ wire.dataPtr) ▸ (wire.above req reqLo).trans tag
    have ⟨hNe1, hNe8⟩ := memReadU32_ne_of_lowByte hOpByte
    have hNoSign0 : ∀ info, cpiCalleeIsSigner v.mem inv 0 info = false := fun info => by
      unfold cpiCalleeIsSigner
      split
      · rfl
      · have hM := hinv ▸ wire.metas
        simp [hM, matcherMetas, expectedCpiMetasList, expectedCpiMeta, roMetas_none_signer']
    unfold isSystemProgInv memIsZero32 at hSys
    unfold defaultCpiHandler at hPolSys
    split at hPolSys
    · cases hPolSys
    · dsimp only at hPolSys
      simp only [hSys, ↓reduceIte] at hPolSys
      split at hPolSys
      · cases hPolSys
      · split at hPolSys
        · split at hPolSys
          · cases hPolSys
          · split at hPolSys
            · simp only [hNoSign0, Bool.not_false, Bool.true_or, ↓reduceIte] at hPolSys
              cases hPolSys
            · cases hPolSys
        · simp only [beq_iff_eq, hNe8, hNe1, ↓reduceIte] at hPolSys
          cases hPolSys
  have hOwn40 : (AccountView.ownerPtr ctx).toNat = ctx.toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hLam72 : (ctx + ABI.accLamportsOffset).toNat = ctx.toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hLen80 : (ctx + ABI.accLamportsOffset + 8).toNat = ctx.toNat + 80 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := ctx + ABI.accLamportsOffset) (b := 8) (by omega)
    omega
  have hDat88 : (AccountView.dataPtr ctx).toNat = ctx.toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hInfoEq : ∀ info ∈ inv.infos, cpiMetaAllowsWrite v.mem inv info = true →
      info = expectedCpiInfo u ((u.stackSp - reserve) +
        UInt64.ofNat (40 + 16 * (matcherMetas ctx roAccs).length)) ctx := by
    intro info hMemInfo hAllow
    have hKeyEq : memReadPubkey v.mem info.keyPtr = memReadPubkey v.mem (AccountView.keyPtr ctx) := by
      unfold cpiMetaAllowsWrite at hAllow
      split at hAllow
      · cases hAllow
      · have hM := hinv ▸ wire.metas
        simp only [hM, matcherMetas, expectedCpiMetasList, List.any_cons, roMetas_none_writable',
          Bool.or_false, expectedCpiMeta, Bool.and_eq_true] at hAllow
        exact (memEq32_iff_memReadPubkey v.mem _ _).mp hAllow.2
    have hAboveAcc : ∀ a ∈ matcherInfos ctx roAccs,
        readPubkey v (AccountView.keyPtr a) = readPubkey u (AccountView.keyPtr a) := fun a ha => by
      have hA := hHdrs a ha
      have hKp : (AccountView.keyPtr a).toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      exact readPubkey_eq_of_memEqRange (by omega) fun y hy => wire.above y (Nat.le_trans (by omega) hy.1)
    have hInf := hinv ▸ wire.infos
    rw [hInf] at hMemInfo
    simp only [matcherInfos, expectedCpiInfosList, List.mem_cons] at hMemInfo
    rcases hMemInfo with rfl | hInRo
    · rfl
    · obtain ⟨a, ha, hK⟩ := infos_mem_keyPtr' u info _ roAccs hInRo
      rw [hK] at hKeyEq
      exact absurd ((hAboveAcc a (List.mem_cons_of_mem _ ha)).symm.trans
        (hKeyEq.trans (hAboveAcc ctx List.mem_cons_self))) (hRoDistinct a ha)
  have hCallOk : hCpi v.mem inv = (0, proposal (callArgs (u.stackSp - reserve)
      (matcherMetas ctx roAccs) (matcherInfos ctx roAccs) 0 0) v) := by
    rw [← hHdl, ← wire.handler]
    exact hSuc
  intro x hx
  have hxLo : ctx.toNat + 40 ≤ x.toNat := by
    have := hx.1
    omega
  have hxHi : x.toNat < ctx.toNat + 72 := by
    have := hx.2
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega
  have hDisj (info : CpiAccountInfo) (hMem : info ∈ inv.infos) (hAllow : cpiMetaAllowsWrite v.mem inv info = true) :
      ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
      ¬ inSpan info.lamportsPtr 8 x ∧
      (¬ inSpan (info.infoPtr + 16) 8 x ∧ ¬ inSpan (info.lamportsPtr + 8) 8 x) := by
    have hEq := hInfoEq info hMem hAllow
    subst hEq
    have hSub := UInt64.toNat_sub_of_le u.stackSp reserve (UInt64.le_iff_toNat_le.mpr (by omega))
    have hInfPos : 1 ≤ (matcherInfos ctx roAccs).length := Nat.succ_le_succ (Nat.zero_le _)
    have hA1 := u64_add_ofNat_toNat_noWrap (a := u.stackSp - reserve)
      (k := 40 + 16 * (matcherMetas ctx roAccs).length) (by omega)
    have hA2 := u64_add_ofNat_toNat_noWrap
      (a := (u.stackSp - reserve) + UInt64.ofNat (40 + 16 * (matcherMetas ctx roAccs).length))
      (k := 16) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      unfold inSpanNat expectedCpiInfo at h
      dsimp only at h
      omega
    · intro h
      unfold inSpan expectedCpiInfo at h
      dsimp only at h
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega
    · intro h
      unfold inSpan expectedCpiInfo at h
      dsimp only at h
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h16 : (16 : UInt64) = UInt64.ofNat 16 := rfl
      rw [h16] at h
      omega
    · intro h
      unfold inSpan expectedCpiInfo at h
      dsimp only at h
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega
  have hPropEqOfPre (j : Nat) (hj : j < (u.readU64 (ctx + ABI.accDataLenOffset)).toNat)
      (hNz : u.mem (AccountView.dataPtr ctx + UInt64.ofNat j) ≠ 0) :
      proposal (callArgs (u.stackSp - reserve) (matcherMetas ctx roAccs)
        (matcherInfos ctx roAccs) 0 0) v x = v.mem x := by
    -- Model-level step: uses the CPI-entry `memAllZero` clause (`ChainExt.lean:684`), not a real-Agave rule.
    refine (hPol.2 v.mem _ inv hNotSpl hNotSys hNotProg hCallOk).1 x
      (fun info hM hA _ => (hDisj info hM hA).1)
      (fun info hM hA => (hDisj info hM hA).2.1)
      (fun info hM hA _ => (hDisj info hM hA).2.2) ?_
    intro info hM hA _ hZero
    have hEq := hInfoEq info hM hA
    subst hEq
    have hDataJLo : u.stackSp.toNat ≤ (AccountView.dataPtr ctx + UInt64.ofNat j).toNat := by
      have := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr ctx) (k := j) (by omega)
      omega
    have hVnz : v.mem (AccountView.dataPtr ctx + UInt64.ofNat j) ≠ 0 := by
      rw [wire.above _ hDataJLo]
      exact hNz
    have hFalse := memAllZero_false_of_nonzero j (u.readU64 (ctx + ABI.accDataLenOffset)).toNat
      (AccountView.dataPtr ctx) hj hVnz
    simp only [expectedCpiInfo] at hZero
    rw [hFalse] at hZero
    cases hZero
  have hPropEq : proposal (callArgs (u.stackSp - reserve) (matcherMetas ctx roAccs)
      (matcherInfos ctx roAccs) 0 0) v x = v.mem x := by
    rcases hKeepOwn with ⟨j, hj, hNz⟩ | ⟨hZeroPost, j, hj, hPostNz⟩
    · exact hPropEqOfPre j hj hNz
    · apply Classical.byContradiction
      intro hNeProp
      let info0 := expectedCpiInfo u ((u.stackSp - reserve) +
        UInt64.ofNat (40 + 16 * (matcherMetas ctx roAccs).length)) ctx
      have hMem0 : info0 ∈ inv.infos := by
        have hInf := hinv ▸ wire.infos
        rw [hInf]
        exact List.mem_cons_self
      have hAllowOwn : cpiMetaAllowsWrite v.mem inv info0 = true ∧
          memEq32 v.mem info0.ownerPtr inv.progKeyPtr = true := by
        apply Classical.byContradiction
        intro hNotBoth
        apply hNeProp
        refine (hPol.2 v.mem _ inv hNotSpl hNotSys hNotProg hCallOk).1 x
          (fun info hM hA _ => (hDisj info hM hA).1)
          (fun info hM hA => (hDisj info hM hA).2.1)
          (fun info hM hA _ => (hDisj info hM hA).2.2) ?_
        intro info hM hA hOwn _
        have hEq := hInfoEq info hM hA
        subst hEq
        exact absurd ⟨hA, hOwn⟩ hNotBoth
      have hZeroJ := hZeroPost v.mem _ inv hNotSpl hNotSys hNotProg hCallOk
        info0 hMem0 hAllowOwn.1 hAllowOwn.2 ⟨x, hx, hNeProp⟩ j hj
      have hWbJ := res.writeback (AccountView.dataPtr ctx + UInt64.ofNat j)
      split at hWbJ
      · exact hPostNz (hWbJ.trans hZeroJ)
      · have hDataJLo : u.stackSp.toNat ≤ (AccountView.dataPtr ctx + UInt64.ofNat j).toNat := by
          have := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr ctx) (k := j) (by omega)
          omega
        have hPreNz : u.mem (AccountView.dataPtr ctx + UInt64.ofNat j) ≠ 0 := by
          rw [← wire.above _ hDataJLo, ← hWbJ]
          exact hPostNz
        exact hNeProp (hPropEqOfPre j hj hPreNz)
  have hWb := res.writeback x
  rw [hPropEq, ite_self] at hWb
  exact ((wire.above x (by omega)).symm.trans hWb.symm)

theorem invokeMatcher_bundle_frame {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas sg ix pid metas.length)
    {reserve : UInt64} {prog : AccountView} {roAccs : List AccountView} {req len : UInt64} {sP sC : SvmState}
    (h5 : 5 < metas.length) (nd5 : b.nonDup ⟨5, h5⟩ = true)
    (hSetup : MatcherCpiSetup sP reserve (b.slotPtr 5) roAccs)
    (hHdr5 : AccMemUnchanged b.sPre sP (b.slotPtr 5) 88)
    (hSpLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    (hRun : invokeMatcher reserve prog (b.slotPtr 5) roAccs ⟨req, len⟩ sP = .ok () sC) :
    StackStep sP sC reserve.toNat ∧
    (∀ x : Ptr, sP.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sC.mem x = sP.mem x) ∧
    MemStackOr sP sC (b.inDirtySlots [5]) ∧
    (∀ i : Fin metas.length, b.nonDup i = true → i.val ≠ 5 →
      AccMemUnchanged sP sC (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) := by
  have ⟨hAl, hFit, hRoom, hHdrs, _⟩ := hSetup
  obtain ⟨_, _, _, _, cFrame⟩ := CpiInvokeAuto.invokeSigned_spec hAl hFit hRoom hHdrs hRun
  have ⟨_, _, _, hOut⟩ := matcherCpi_frame hSetup hRun
  have i5 := b.slot_info (i := ⟨5, h5⟩) nd5
  dsimp only at i5
  have hS5 := hHdrs (b.slotPtr 5) (List.mem_cons_self)
  have hL80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h80 := u64_add_toNat_noWrap (a := b.slotPtr 5) (b := ABI.accDataLenOffset) (by omega)
  have hDlenEq : sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct ⟨5, h5⟩).data.size := by
    have hEq := readU64_eq_of_memEqRange (a := b.slotPtr 5 + ABI.accDataLenOffset) (s1 := sP) (s2 := b.sPre)
      (by omega) fun x hx =>
        (hHdr5 x ⟨UInt64.le_iff_toNat_le.mpr (by
          have := hx.1
          omega), by
          have := hx.2
          omega⟩).symm
    exact hEq.trans i5.2.2.2.2.2.2.1
  have hMaxA : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSz5Lt : (b.acct ⟨5, h5⟩).data.size < 2 ^ 64 := by
    have := i5.2.1
    omega
  have hSumLt : (b.acct ⟨5, h5⟩).data.size + 10240 < 2 ^ 64 := by
    have := i5.2.1
    omega
  have hDlenNat : (sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat = (b.acct ⟨5, h5⟩).data.size := by
    rw [hDlenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSz5Lt]
  have hMaxInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hDlenNw : sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) ≤
      sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_add, hDlenNat, hMaxInc, Nat.mod_eq_of_lt hSumLt]
    omega
  have hIn5 (x : Ptr) (hx : sP.stackSp.toNat ≤ x.toNat) (hNot : ¬ OutsideMatcherCtx sP (b.slotPtr 5) x) :
      b.inDirtySlots [5] x := by
    refine ⟨⟨5, h5⟩, List.mem_singleton.mpr rfl, nd5, ?_⟩
    change (b.slotPtr 5).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 5).toNat + (88 + (b.acct ⟨5, h5⟩).data.size + 10240)
    unfold OutsideMatcherCtx at hNot
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h88' : ABI.accDataOffset.toNat = 88 := rfl
    have hP72 := u64_add_toNat_noWrap (a := b.slotPtr 5) (b := ABI.accLamportsOffset) (by omega)
    have hP40 := u64_add_toNat_noWrap (a := b.slotPtr 5) (b := ABI.accOwnerOffset) (by omega)
    have hP88 := u64_add_toNat_noWrap (a := b.slotPtr 5) (b := ABI.accDataOffset) (by omega)
    have hP80' := u64_add_toNat_noWrap (a := b.slotPtr 5 + ABI.accLamportsOffset) (b := 8) (by omega)
    have hEnd5 := i5.2.1
    have hLo5 := i5.1
    have hSub (p len : UInt64) (hLoP : b.slotPtr 5 ≤ p) (hPnw : p.toNat + len.toNat ≤ 2 ^ 64)
        (hLt : x - p < len) : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + len.toNat := by
      have hLtN := UInt64.lt_iff_toNat_lt.mp hLt
      by_cases hxp : p.toNat ≤ x.toNat
      · rw [UInt64.toNat_sub_of_le x p (UInt64.le_iff_toNat_le.mpr hxp)] at hLtN
        exact ⟨hxp, by omega⟩
      · exfalso
        have hSubW : (x - p).toNat = 2 ^ 64 - p.toNat + x.toNat := by
          rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
        omega
    have hOr : (x - (b.slotPtr 5 + ABI.accLamportsOffset) < 8) ∨
        (x - AccountView.ownerPtr (b.slotPtr 5) < 32) ∨
        (x - (b.slotPtr 5 + ABI.accLamportsOffset + 8) < 8) ∨
        (x - AccountView.dataPtr (b.slotPtr 5) <
          sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE) := by
      by_cases h1 : x - (b.slotPtr 5 + ABI.accLamportsOffset) < 8
      · exact .inl h1
      · by_cases h2 : x - AccountView.ownerPtr (b.slotPtr 5) < 32
        · exact .inr (.inl h2)
        · by_cases h3 : x - (b.slotPtr 5 + ABI.accLamportsOffset + 8) < 8
          · exact .inr (.inr (.inl h3))
          · by_cases h4 : x - AccountView.dataPtr (b.slotPtr 5) <
                sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE
            · exact .inr (.inr (.inr h4))
            · exact False.elim (hNot ⟨hx, hDlenNw, h1, h2, h3, h4⟩)
    rcases hOr with h1 | h2 | h3 | h4
    · have ⟨a1, a2⟩ := hSub _ 8 (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega) h1
      exact ⟨by omega, by omega⟩
    · have hOwnEq : AccountView.ownerPtr (b.slotPtr 5) = b.slotPtr 5 + ABI.accOwnerOffset := rfl
      rw [hOwnEq] at h2
      have ⟨a1, a2⟩ := hSub _ 32 (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega) h2
      exact ⟨by omega, by omega⟩
    · have ⟨a1, a2⟩ := hSub _ 8 (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega) h3
      exact ⟨by omega, by omega⟩
    · have hDatEq : AccountView.dataPtr (b.slotPtr 5) = b.slotPtr 5 + ABI.accDataOffset := rfl
      rw [hDatEq] at h4
      have hSumN : (sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE).toNat =
          (b.acct ⟨5, h5⟩).data.size + 10240 := by
        rw [UInt64.toNat_add, hDlenNat, hMaxInc, Nat.mod_eq_of_lt (by omega)]
      have hBound : (b.slotPtr 5 + ABI.accDataOffset).toNat +
          (sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE).toNat ≤ 2 ^ 64 := by
        rw [hSumN]
        omega
      have ⟨a1, a2⟩ := hSub _ _ (UInt64.le_iff_toNat_le.mpr (by omega)) hBound h4
      rw [hSumN] at a2
      rw [hP88] at a1 a2
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) a1, ?_⟩
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact Nat.lt_of_lt_of_le a2 (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
  refine ⟨cFrame.stack, fun x hxLo hxHi => ?_, fun x hxNot => ?_, fun i ndi hne x hx => ?_⟩
  · by_cases hO : OutsideMatcherCtx sP (b.slotPtr 5) x
    · exact hOut x hO
    · obtain ⟨j, hj, ndj, hIn⟩ := hIn5 x hxLo hO
      have hEq5 : j = ⟨5, h5⟩ := Fin.ext (List.mem_singleton.mp hj)
      subst hEq5
      have hjLo := (b.slot_info ndj).1
      have h1 := hIn.1
      change (b.slotPtr 5).toNat ≤ x.toNat at h1
      omega
  · have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hxNot (.inl hlt)
    have hSpLe : sP.stackSp.toNat ≤ x.toNat := Nat.le_trans hRoom.2 hGe
    by_cases hO : OutsideMatcherCtx sP (b.slotPtr 5) x
    · exact hOut x hO
    · exact absurd (.inr (hIn5 x hSpLe hO)) hxNot
  · have hiInfo := b.slot_info ndi
    dsimp only at hiInfo
    have hGe : ACC_MEM_LO.toNat ≤ x.toNat := by
      have := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := 88) (by omega)
      have := hx.1
      change (b.slotPtr i.val + 88).toNat ≤ x.toNat at this
      omega
    have hSpLe : sP.stackSp.toNat ≤ x.toNat := Nat.le_trans (Nat.le_trans hRoom.2 hSpLo) hGe
    by_cases hO : OutsideMatcherCtx sP (b.slotPtr 5) x
    · exact (hOut x hO).symm
    · exfalso
      obtain ⟨j, hj, ndj, hInJ⟩ := hIn5 x hSpLe hO
      have hEq5 : j = ⟨5, h5⟩ := Fin.ext (List.mem_singleton.mp hj)
      subst hEq5
      have hInI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i.val)
          (c.acctOrEmpty (metas[i.val]'i.isLt).key).data.size x := by
        have := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := 88) (by omega)
        have h1 := hx.1
        have h2 := hx.2
        have hSzILt : (b.acct i).data.size < 2 ^ 64 := by
          have := hiInfo.2.1
          omega
        change (b.slotPtr i.val + 88).toNat ≤ x.toNat at h1
        change x.toNat < (b.slotPtr i.val + 88).toNat + (UInt64.ofNat (b.acct i).data.size).toNat at h2
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzILt] at h2
        change (b.slotPtr i.val).toNat ≤ x.toNat ∧
          x.toNat < (b.slotPtr i.val).toNat + (88 + (b.acct i).data.size + 10240)
        exact ⟨by omega, by omega⟩
      exact inSlotFull_disjoint_of_ne c metas sg ix pid b.hB i.isLt h5 hne
        (b.hNonDup i ndi) (b.hNonDup ⟨5, h5⟩ nd5) hInJ hInI

open LeanSVM.Verify.CpiInvokeAuto in
/-- **The matcher program is not SPL Token.** A successful matcher CPI whose request starts with byte `2`
    was not dispatched to the SPL Token program: under `CpiPolicyAgave` that program runs the reference
    handler, which rejects instruction tag `2` on these accounts. -/
theorem cpi_not_spl {pid : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi)
    {prog a a1 a2 : AccountView} {req len n : UInt64} {w1 w2 : UInt8} {u t : SvmState} (hHdl : u.cpiHandler = hCpi)
    (room : StackRoom u 256) (headers : ∀ e ∈ typedEntries n a a1 a2 1 w1 w2, AccountHeader e.1)
    (reqLo : u.stackSp.toNat ≤ req.toNat) (tag : u.mem req = 2) (hLen : 1 ≤ len.toNat)
    (keyLo : u.stackSp.toNat ≤ prog.keyPtr.toNat) (keyNw : prog.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (run : callExternalSigned prog ⟨req, len⟩ n a 1 a1 w1 a2 w2 u = .ok () t) :
    readPubkey u prog.keyPtr ≠ splTokenProgId := fun spl => by
  obtain ⟨v, success, -, wire, -⟩ := typedExternal_spec room headers run
  generalize hinv : (⟨u.stackSp - 256, u.stackSp - 256 + 88, n, 0, 0⟩ : CpiCallArgs).inv v = inv at success
  have token := (isSplTokenV1Inv_iff_readPubkey v inv).mpr ((congrArg (readPubkey v) (hinv ▸ wire.programPtr)).trans
    ((readPubkey_eq_of_memEqRange keyNw fun x hx => wire.above x (Nat.le_trans keyLo hx.1)).trans spl))
  have policy := hPol.1 v.mem inv (Or.inl token)
  rw [← hHdl, success] at policy
  obtain ⟨w0, w1, w2, w3⟩ := token
  have positive : ¬ inv.dataLen < 1 :=
    fun lt => Nat.not_lt.mpr hLen (UInt64.lt_iff_toNat_lt.mp ((hinv ▸ wire.dataLen) ▸ lt))
  have opcode : v.mem inv.dataPtr = 2 := (hinv ▸ wire.dataPtr) ▸ (wire.above req reqLo).trans tag
  unfold defaultCpiHandler at policy
  split at policy
  · cases policy
  · simp (config := { decide := true }) only [w0, w1, w2, w3, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1,
      CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3, positive, opcode, Prod.mk.injEq, false_and, ↓reduceIte] at policy

section Handler
variable {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- The full slot bundle of a transaction: slot `i` counts as non-duplicate when its serialized spec says so. -/
def fullB (hB : AgaveTxBounds c metas sg ix) (pid : Pubkey) : TxSlotBundle c metas sg ix pid metas.length :=
  ⟨hB, Nat.le_refl _, fun i =>
    !((txAccSpecs c metas sg)[i.val]'(by simpa only [txAccSpecs_length] using i.isLt)).isDup, fun i h => by
      simpa only [Bool.not_eq_true'] using h⟩

/-- Slot indices whose account data a `k`-offer opcode 23 run may write: dex, taker, LP and the offered markets. -/
def offered (k : UInt64) : List Nat := 0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·)

/-- State of a successful opcode 23 run right after the matcher CPI: `sP` is the state before the CPI, `sC`
    the state after it, `k` the offer count and `mktArr` / `ctxBuf` two of the handler's stack buffers. -/
structure Mid (w : TypedWorld) (hB : AgaveTxBounds c metas sg ix) {hCpi : VerifyCpiHandler}
    (post : SvmState) (k mktArr ctxBuf : UInt64) (sP sC : SvmState) : Prop where
  l6 : 6 ≤ metas.length
  hk : k ≤ MAX_LEGS
  k1 : k ≥ 1
  dex : Owned (fullB hB w.progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX
  tk : Owned (fullB hB w.progId) ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned (fullB hB w.progId) ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  mkt : ∀ j : UInt64, j < k → ∃ h : 6 + j.toNat < metas.length,
    Owned (fullB hB w.progId) ⟨6 + j.toNat, h⟩ Market.size MAGIC_MARKET ∧
      sP.readU64 (mktArr + j * 8) = (fullB hB w.progId).slotPtr (6 + j.toNat)
  agP : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sP.mem x = (fullB hB w.progId).sPre.mem x
  nd5 : (fullB hB w.progId).nonDup ⟨5, by omega⟩ = true
  wr5 : metaIsWritable metas ((fullB hB w.progId).key ⟨5, by omega⟩) = true
  acc : MemStackOr sP sC ((fullB hB w.progId).inDirtySlots [5])
  oth : ∀ i : Fin metas.length, (fullB hB w.progId).nonDup i = true → i.val ≠ 5 →
    AccMemUnchanged sP sC ((fullB hB w.progId).dataPtr i.val) (UInt64.ofNat ((fullB hB w.progId).acct i).data.size)
  stk : ∀ x : Ptr, sP.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sC.mem x = sP.mem x
  geo : 60000 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ mktArr.toNat ∧
    mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧ sP.stackSp.toNat ≤ ctxBuf.toNat
  mc : ∃ a, c.accts ((fullB hB w.progId).key ⟨5, by omega⟩) = some a ∧ a.owner ≠ w.progId
  ctxOwnerNeSpl : ∀ a, c.accts ((fullB hB w.progId).key ⟨5, by omega⟩) = some a → a.owner ≠ splTokenProgId
  ctxOwnerEq :
    ((∃ j, j < (c.acctOrEmpty ((fullB hB w.progId).key ⟨5, by omega⟩)).data.size ∧
        byteArrayRead (c.acctOrEmpty ((fullB hB w.progId).key ⟨5, by omega⟩)).data j ≠ 0) ∨
      (MatcherCtxZeroAtExit w.progId hCpi ∧
        ∃ j, j < (c.acctOrEmpty ((fullB hB w.progId).key ⟨5, by omega⟩)).data.size ∧
          sC.mem ((fullB hB w.progId).dataPtr 5 + UInt64.ofNat j) ≠ 0)) →
    AccMemUnchanged (fullB hB w.progId).sPre sC (AccountView.ownerPtr ((fullB hB w.progId).slotPtr 5)) 32
  ctxKey : (fullB hB w.progId).key ⟨5, by omega⟩ ≠ w.vaultKey
  sz5 : 4 ≤ ((fullB hB w.progId).acct ⟨5, by omega⟩).data.size
  v5 : SpanValid ((fullB hB w.progId).dataPtr 5) 4
  run : ∃ seq pidPtr ixPtr after trail, twmTail ((fullB hB w.progId).dataPtr 0) ((fullB hB w.progId).dataPtr 1)
    ((fullB hB w.progId).dataPtr 3) ((fullB hB w.progId).dataPtr 5) seq pidPtr ixPtr after trail ctxBuf mktArr k sC =
      .ok () post

/-! ### Handler entry through the matcher CPI -/
private theorem add_k_le {n k : UInt64} {L : Nat} (hn : n.toNat ≤ 7) (hk : k.toNat ≤ 8) (hL : L < 2 ^ 64)
    (h : n + k ≤ UInt64.ofNat L) : n.toNat + k.toNat ≤ L := by
  have h0 := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hL,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hn hk) (by decide))] at h0
  exact h0

/-- **Opcode 23 through the matcher CPI.** A successful `tradeWithMatcherEntry` run reaches `Mid`. -/
theorem twm_mid (w : TypedWorld) {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (run : tradeWithMatcherEntry ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (k mktArr ctxBuf : UInt64) (sP sC : SvmState), Mid w hB (hCpi := hCpi) post k mktArr ctxBuf sP sC := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix w.progId hCpi hB
  have hsp : (serializeTxWithCpi c metas sg ix w.progId hCpi).stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 ∧ 65536 ≤ STACK_MEM_HI.toNat := by
    decide
  generalize hs : serializeTxWithCpi c metas sg ix w.progId hCpi = s at run hv hsp
  rw [tradeWithMatcherEntry_eq] at run
  obtain ⟨hL, accs, hSlots, _, run⟩ := withPrefixWithDup_ok (by decide) (fun _ => trivial) hv run
  obtain ⟨a0, n0⟩ := hSlots 0
  obtain ⟨a1, n1⟩ := hSlots 1
  obtain ⟨a2, n2⟩ := hSlots 2
  obtain ⟨a3, n3⟩ := hSlots 3
  obtain ⟨a4, n4⟩ := hSlots 4
  obtain ⟨a5, n5⟩ := hSlots 5
  have hLenAdd : UInt64.ofNat ((txAccSpecs c metas sg).length - 6) + 6 =
      UInt64.ofNat (txAccSpecs c metas sg).length := UInt64.toNat_inj.mp (by
    have hlt := hv.lenLt64
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      show (6 : UInt64).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega : (txAccSpecs c metas sg).length - 6 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hL, Nat.mod_eq_of_lt hlt])
  unfold tradeWithMatcherBody at run
  simp only [a0, a1, a2, a3, a4, a5, hLenAdd, prepOffersLoopDsl_eq, validateMatcherHeaderDsl_eq,
    settleOffersLoopDsl_eq, invokeMatcher1Dsl_eq_dsl, invokeMatcher3Dsl_eq_dsl] at run
  svm_symexec run using [checkMatcher_ok_step, getClockSlot_foot]
  obtain ⟨afterMkts, sP, hPrep, run⟩ := (bind_ok_iff ..).mp run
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
  have c8 : s₁₈.readU64 (ctxBuf + 8) = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size := by
    svm_frame_close
  have c24 : s₁₈.readU64 (ctxBuf + 24) = mktArr := by svm_frame_close
  have c32 : s₁₈.readU64 (ctxBuf + 32) = reqBuf := by svm_frame_close
  generalize s₄.readU64 (ctxBuf + 40) = k at *
  have c40 : s₁₈.readU64 (ctxBuf + 40) = k := by svm_frame_close
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hn := add_k_le (by decide) k8 hv.lenLt64 hreq_2
  obtain ⟨fP, spP, rfl, -, entP, hhP⟩ := prep_mkt (nthCursorAt ACC_MEM_LO (txAccSpecs c metas sg) 6) ctxBuf 0 s s₁₈ sP
    afterMkts hv (fun x lo => ag18s x (by omega)) ⟨by omega, by omega, by omega⟩ (by omega) c8 c24 c32 c40 hreq_1.2 hn
    rfl (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hPrep
  have agP (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) : sP.mem x = s.mem x :=
    (fP.mem x fun h => h.elim (fun lt => absurd lt (by omega)) fun w => absurd w.2 (by omega)).trans (ag18s x lo)
  have len6 : 6 ≤ metas.length := txAccSpecs_length c metas sg ▸ hL
  let b : TxSlotBundle c metas sg ix w.progId metas.length := fullB hB w.progId
  have bm (x : Ptr) : b.sPre.mem x = s.mem x := hs ▸ rfl
  have bnd {i : Fin metas.length} (h : ((txAccSpecs c metas sg)[i.val]'(by
      simpa only [txAccSpecs_length] using i.isLt)).isDup = false) : b.nonDup i = true := by
    simpa only [b, fullB, Bool.not_eq_true']
  have pid (u : SvmState) (ag : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      readPubkey u (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) = w.progId := by
    have pidAt := CpiCallerFrame.afterAccsPtr_toNat hv
    have nwI := hv.noWrap
    have : (8 : UInt64).toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg)) (b := 8) (by omega)
    have := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8)
      (b := UInt64.ofNat ix.size) (by omega)
    rw [readPubkey_eq_of_memEqRange (s2 := s) (by omega) fun _ hx => ag _ (Nat.le_trans (by omega) hx.1)]
    exact hs ▸ (serializeTxWithCpi_readPubkey ..).trans (serializeTx_progId_eq c metas sg ix w.progId hB)
  have own {i : Fin metas.length} {sz : UInt64} {mg : UInt32} {u : SvmState} (nd : b.nonDup i = true)
      (fit : 4 ≤ sz.toNat) (ag : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x)
      (wr : u.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0)
      (ow : accOwner u (b.slotPtr i.val) =
        readPubkey u (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size))
      (ln : u.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz) (mg' : u.readU32 (b.dataPtr i.val) = mg) :=
    Owned.of_checks nd fit (fun x hx => (ag x (Nat.le_trans (b.slot_info nd).1 hx.1)).trans (bm x).symm) wr
      (ow.trans (pid u ag)) ln mg'
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    own (bnd n0) (by decide) (fun x lo => ag4 x (by omega)) hrequireWritable howned howned_1 howned_2
  have tko : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    own (bnd n1) (by decide) (fun x lo => ag4 x (by omega)) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lpo : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    own (bnd n3) (by decide) (fun x lo => ag4 x (by omega)) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have mko (j : UInt64) (hj : j < k) : ∃ h : 6 + j.toNat < metas.length,
      Owned b ⟨6 + j.toNat, h⟩ Market.size MAGIC_MARKET ∧ sP.readU64 (mktArr + j * 8) = b.slotPtr (6 + j.toNat) :=
    let ⟨hn', nd, cell, _, ag, wr, ow, ln, mg⟩ := entP j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hj
    ⟨txAccSpecs_length c metas sg ▸ hn', own (bnd nd) (by decide) ag wr ow ln mg, cell⟩
  obtain ⟨_, _, hEq5, _, hMNePid, hMCtxOwn⟩ := checkMatcher_ok_step _ _ _ _ _ _ hcheckMatcher
  have hdl : sP.cpiHandler = hCpi :=
    have h4 : s₄.cpiHandler = s.cpiHandler := by svm_frame_close
    have h5 : s₅.cpiHandler = s₄.cpiHandler := congrArg SvmState.cpiHandler hEq5
    have h6 : s₆.cpiHandler = s₅.cpiHandler := (SvmCpiPres.bind (SvmCpiPres.stackAlloc _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.sysGetClock _) fun _ =>
        SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ => SvmCpiPres.loadU64 _ _) _ _ _ hgetClockSlot
    have h18 : s₁₈.cpiHandler = s₆.cpiHandler := by svm_frame_close
    ((((hhP.trans h18).trans h6).trans h5).trans h4).trans (hs ▸ rfl)
  obtain ⟨hPre, room, hHdr⟩ := prep_slots b hv bm agP
  have r3 := room (n := 3) (by omega) n3
  have r4 := room (n := 4) (by omega) n4
  have r5 := room (n := 5) (by omega) n5
  have spP : sP.stackSp.toNat = s₁₈.stackSp.toNat := congrArg UInt64.toNat spP
  have t18 : s₁₈.readU8 (reqBuf + 0) = 2 := by svm_frame_close
  have tag : sP.mem reqBuf = 2 := (fP.mem reqBuf fun h => h.elim (fun lt => absurd lt (by omega))
    fun w => absurd w.1 (by omega)).trans (UInt64.add_zero reqBuf ▸ t18)
  have ⟨k8', o40⟩ : ABI.accKeyOffset.toNat = 8 ∧ ABI.accOwnerOffset.toNat = 40 := ⟨rfl, rfl⟩
  have kp := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) (b := ABI.accKeyOffset) (by omega)
  have kLo : sP.stackSp.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)).toNat := by
    change _ ≤ (_ + ABI.accKeyOffset).toNat
    omega
  have kNw : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)).toNat + 32 ≤ 2 ^ 64 := by
    change (_ + ABI.accKeyOffset).toNat + 32 ≤ _
    omega
  have oNw : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)).toNat + 32 ≤ 2 ^ 64 := by
    have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (b := ABI.accOwnerOffset)
      (by omega)
    change (_ + ABI.accOwnerOffset).toNat + 32 ≤ _
    omega
  have hReqLenPos : 1 ≤ (32 + k * 48).toNat := by svm_u64_arith
  have hKeyP (i : Fin metas.length) (ndi : b.nonDup i = true) :
      readPubkey sP (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
    have hi := b.slot_info ndi
    have := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accKeyOffset) (by omega)
    have hEq := readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (b.slotPtr i.val)) (s1 := sP) (s2 := b.sPre) (by
      change (_ + ABI.accKeyOffset).toNat + 32 ≤ _
      omega) fun x hx => (agP x (by
        have := hx.1
        change (_ + ABI.accKeyOffset).toNat ≤ _ at this
        omega)).trans (bm x).symm
    exact hEq.trans (b.lift_read_keyPtr ndi)
  have hKeyNe (i : Fin metas.length) (ndi : b.nonDup i = true) (hNe5 : i.val ≠ 5) :
      readPubkey sP (AccountView.keyPtr (b.slotPtr i.val)) ≠
        readPubkey sP (AccountView.keyPtr (b.slotPtr 5)) := by
    rw [hKeyP i ndi, hKeyP ⟨5, by omega⟩ (bnd n5)]
    exact b.key_ne (Fin.ne_of_val_ne hNe5) ndi (bnd n5)
  have hNePidP : readPubkey sP (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)) ≠ w.progId := by
    have hK4P : readPubkey sP (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)) =
        readPubkey s₄ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)) := by
      refine readPubkey_eq_of_memEqRange kNw fun x hx => ?_
      have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by
        have := hx.1
        change (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + ABI.accKeyOffset).toNat ≤ _ at this
        omega
      exact (agP x hxLo).trans (ag4 x hxLo).symm
    rw [hK4P]
    exact fun e => hMNePid (e.trans (pid s₄ fun x lo => ag4 x (by omega)).symm)
  have i5Pre := b.slot_info (i := ⟨5, by omega⟩) (bnd n5)
  dsimp only at i5Pre
  have hDlenEqP : sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct ⟨5, by omega⟩).data.size := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have := u64_add_toNat_noWrap (a := b.slotPtr 5) (b := ABI.accDataLenOffset) (by omega)
    exact (readU64_eq_of_memEqRange (a := b.slotPtr 5 + ABI.accDataLenOffset) (by omega) fun x hx =>
      (agP x (by
        have := hx.1
        omega)).trans (bm x).symm).trans i5Pre.2.2.2.2.2.2.1
  have hDlenNatP : (sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat = (b.acct ⟨5, by omega⟩).data.size := by
    have hSzLt : (b.acct ⟨5, by omega⟩).data.size < 2 ^ 64 := by
      have := i5Pre.2.1
      omega
    rw [hDlenEqP, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
  have hDlenNwP : (AccountView.dataPtr (b.slotPtr 5)).toNat +
      (sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat + 10240 ≤ 2 ^ 64 := by
    have hDat88 : (AccountView.dataPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hEnd5 := i5Pre.2.1
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have hNzLift :
      (∃ j, j < (b.acct ⟨5, by omega⟩).data.size ∧ byteArrayRead (b.acct ⟨5, by omega⟩).data j ≠ 0) →
      ∃ j, j < (sP.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat ∧
        sP.mem (AccountView.dataPtr (b.slotPtr 5) + UInt64.ofNat j) ≠ 0 := by
    rintro ⟨j, hj, hNz⟩
    refine ⟨j, hDlenNatP.symm ▸ hj, ?_⟩
    have hDat88 : (AccountView.dataPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hEnd5 := i5Pre.2.1
    have hJLo : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr 5) + UInt64.ofNat j).toNat := by
      have := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr 5)) (k := j) (by omega)
      omega
    rw [(agP _ hJLo).trans (bm _).symm, i5Pre.2.2.2.2.2.2.2.2.2 j hj]
    exact hNz
  obtain ⟨seq, pidPtr, ixPtr, after, trail, sC, stk, acc, oth, spC_lo, spC_hi, nspl, ctxOwnC, run⟩ :
      ∃ seq pidPtr ixPtr after trail sC,
      (∀ x : Ptr, sP.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sC.mem x = sP.mem x) ∧
      MemStackOr sP sC (b.inDirtySlots [5]) ∧ (∀ i : Fin metas.length, b.nonDup i = true → i.val ≠ 5 →
        AccMemUnchanged sP sC (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) ∧
      60000 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ ctxBuf.toNat ∧
      readPubkey sP (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)) ≠ splTokenProgId ∧
      (((∃ j, j < (b.acct ⟨5, by omega⟩).data.size ∧ byteArrayRead (b.acct ⟨5, by omega⟩).data j ≠ 0) ∨
        (MatcherCtxZeroAtExit w.progId hCpi ∧
          ∃ j, j < (b.acct ⟨5, by omega⟩).data.size ∧ sC.mem (b.dataPtr 5 + UInt64.ofNat j) ≠ 0)) →
        AccMemUnchanged sP sC (AccountView.ownerPtr (b.slotPtr 5)) 32) ∧
      twmTail (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) (b.dataPtr 5) seq pidPtr ixPtr after trail
        ctxBuf mktArr k sC = .ok () post := by
    split at run
    case' isTrue =>
      rename_i hge
      svm_symexec run using [isNonDupAcc]
      obtain ⟨_, sC, hCall, run⟩ := (bind_ok_iff ..).mp run
      have hlt : 6 + k.toNat < (txAccSpecs c metas sg).length := by
        have : (7 : UInt64).toNat = 7 := rfl
        have := add_k_le (by decide) k8 hv.lenLt64 hge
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
          · exact hKeyNe ⟨6 + k.toNat, txAccSpecs_length c metas sg ▸ hlt⟩ (bnd nd6)
              (show 6 + k.toNat ≠ 5 by omega)
          · exact hKeyNe ⟨3, by omega⟩ (bnd n3) (show (3 : Nat) ≠ 5 by decide)
      obtain ⟨spC_st, stk, acc, oth⟩ := invokeMatcher_bundle_frame b (by omega) (bnd n5) hSetup
        (hHdr (n := 5) (by omega) n5) top.1 hCall
      have nspl := invokeMatcher_not_spl hPol hdl hSetup.1 hSetup.2.1 hSetup.2.2.1 hSetup.2.2.2.1
        (by omega) tag hReqLenPos kLo kNw hCall
      have ctxOwnC : ((∃ j, j < (b.acct ⟨5, by omega⟩).data.size ∧ byteArrayRead (b.acct ⟨5, by omega⟩).data j ≠ 0) ∨
          (MatcherCtxZeroAtExit w.progId hCpi ∧
            ∃ j, j < (b.acct ⟨5, by omega⟩).data.size ∧ sC.mem (b.dataPtr 5 + UInt64.ofNat j) ≠ 0)) →
          AccMemUnchanged sP sC (AccountView.ownerPtr (b.slotPtr 5)) 32 := fun hKeep =>
        invokeMatcher_owner_kept hPol hdl hSetup (by omega) tag hReqLenPos
          kLo kNw hNePidP (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
            (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) i5Pre.2.1)) hDlenNwP
          (hKeep.imp hNzLift fun ⟨hZp, j, hj, hPostNz⟩ => ⟨hZp, j, hDlenNatP.symm ▸ hj, hPostNz⟩) hCall
      have hSpC := spC_st
      dsimp only [StackStep] at hSpC
      exact ⟨_, _, _, _, _, sC, stk, acc, oth, by omega, by omega, nspl, ctxOwnC, run⟩
    case' isFalse =>
      obtain ⟨_, sC, hCall, run⟩ := (bind_ok_iff ..).mp run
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
      have nspl := invokeMatcher_not_spl hPol hdl hSetup.1 hSetup.2.1 hSetup.2.2.1 hSetup.2.2.2.1
        (by omega) tag hReqLenPos kLo kNw hCall
      have ctxOwnC : ((∃ j, j < (b.acct ⟨5, by omega⟩).data.size ∧ byteArrayRead (b.acct ⟨5, by omega⟩).data j ≠ 0) ∨
          (MatcherCtxZeroAtExit w.progId hCpi ∧
            ∃ j, j < (b.acct ⟨5, by omega⟩).data.size ∧ sC.mem (b.dataPtr 5 + UInt64.ofNat j) ≠ 0)) →
          AccMemUnchanged sP sC (AccountView.ownerPtr (b.slotPtr 5)) 32 := fun hKeep =>
        invokeMatcher_owner_kept hPol hdl hSetup (by omega) tag hReqLenPos
          kLo kNw hNePidP (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
            (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) i5Pre.2.1)) hDlenNwP
          (hKeep.imp hNzLift fun ⟨hZp, j, hj, hPostNz⟩ => ⟨hZp, j, hDlenNatP.symm ▸ hj, hPostNz⟩) hCall
      have hSpC := spC_st
      dsimp only [StackStep] at hSpC
      exact ⟨_, _, _, _, _, sC, stk, acc, oth, by omega, by omega, nspl, ctxOwnC, run⟩
  have rk {p : Ptr} (nw : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s p = readPubkey b.sPre p :=
    readPubkey_eq_of_memEqRange nw fun x _ => (bm x).symm
  have rk4 {p : Ptr} (lo : ACC_MEM_LO.toNat ≤ p.toNat) (nw : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey s₄ p = readPubkey s p :=
    readPubkey_eq_of_memEqRange nw fun x hx => ag4 x (Nat.le_trans top.1 (Nat.le_trans lo hx.1))
  have e3 := b.lift_read_keyPtr (i := ⟨4, by omega⟩) (bnd n4)
  have key4 : b.key ⟨4, by omega⟩ ≠ splTokenProgId := fun e =>
    nspl ((readPubkey_eq_of_memEqRange kNw fun x hx => agP x (Nat.le_trans (Nat.le_trans top.1 (Nat.le_trans r4.1 (by
      change _ ≤ (_ + ABI.accKeyOffset).toNat
      omega))) hx.1)).trans ((rk kNw).trans (e3.trans e)))
  have i5 := b.slot_info (i := ⟨5, by omega⟩) (bnd n5)
  have d5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (by omega)
  have sz5 : 16 + k.toNat * 16 ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (b := ABI.accDataLenOffset)
      (by omega)
    have e6 : s₄.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct ⟨5, by omega⟩).data.size :=
      (readU64_eq_of_memEqRange (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5 + ABI.accDataLenOffset)
        (by omega) fun x hx => (ag4 x (by
          have := hx.1
          omega)).trans (bm x).symm).trans i5.2.2.2.2.2.2.1
    change s₅.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5 + ABI.accDataLenOffset) ≥ _ at hreq_5
    rw [hEq5, e6] at hreq_5
    have fit := UInt64.le_iff_toNat_le.mp hreq_5
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat'] at fit
    simp only [UInt64.reduceToNat] at fit
    omega
  obtain ⟨mc, hMc⟩ : ∃ a, c.accts (b.key ⟨5, by omega⟩) = some a := match hc : c.accts (b.key ⟨5, by omega⟩) with
    | some a => ⟨a, hc⟩
    | none => absurd (by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hc] : (b.acct ⟨5, by omega⟩).data.size = 0)
        (by omega)
  have oLo5 : ACC_MEM_LO.toNat ≤ (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)).toNat := by
    have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (b := ABI.accOwnerOffset) (by omega)
    change _ ≤ (_ + ABI.accOwnerOffset).toNat
    omega
  have kLo4 : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)).toNat := by
    change _ ≤ (_ + ABI.accKeyOffset).toNat
    omega
  have own5 : mc.owner = b.key ⟨4, by omega⟩ :=
    ((congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup hMc)).symm.trans i5.2.2.2.2.1.symm).trans
      (((rk oNw).symm.trans ((rk4 oLo5 oNw).symm.trans hMCtxOwn)).trans ((rk4 kLo4 kNw).trans ((rk kNw).trans e3)))
  have notPid : mc.owner ≠ w.progId := fun e =>
    hMNePid ((rk4 kLo4 kNw).trans ((rk kNw).trans (e3.trans ((own5.symm.trans e).trans
      (pid s₄ fun x lo => ag4 x (by omega)).symm))))
  obtain ⟨_, vA, -, -, -, -, hV, hVi, -⟩ := id hInv
  have ctxKey : b.key ⟨5, by omega⟩ ≠ w.vaultKey := fun e =>
    key4 (own5.symm.trans ((Option.some.inj ((e ▸ hMc).symm.trans hV)) ▸ hVi.1))
  have sz4 : 4 ≤ (b.acct ⟨5, by omega⟩).data.size := by omega
  have : (4 : UInt64).toNat = 4 := rfl
  have v5 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)) 4 := ⟨by omega, by omega⟩
  exact ⟨k, mktArr, ctxBuf, sP, sC, ⟨len6, hreq_1.2, hreq_1.1, dex, tko, lpo, mko,
    fun x lo => (agP x lo).trans (bm x).symm, bnd n5,
    i5.2.2.2.2.2.2.2.2.1.mp fun h => hrequireWritable_3
      ((ag4 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5 + ABI.accIsWritableOffset) (by
      have := i5.1
      have : ABI.accIsWritableOffset.toNat = 2 := rfl
      have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)
        (b := ABI.accIsWritableOffset) (by omega)
      omega)).trans ((bm _).symm.trans h)), acc,
    oth, stk, ⟨spC_lo, spC_hi, by omega, by omega, by omega⟩, ⟨mc, hMc, notPid⟩,
    fun a ha => by
      cases Option.some.inj (ha.symm.trans hMc)
      exact own5 ▸ key4,
    fun hNz x hx =>
      have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by
        have := hx.1
        change (AccountView.ownerPtr (b.slotPtr 5)).toNat ≤ x.toNat at this
        have hOwn40 : (AccountView.ownerPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 40 :=
          u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        omega
      ((bm x).trans (agP x hxLo).symm).trans (ctxOwnC hNz x hx),
    ctxKey, sz4, v5, _, _, _, _, _, run⟩⟩
end Handler

/-! ### Opcode 23 -/
/-- **Opcode 23.** The compiled `handleTradeWithMatcher` preserves the invariant, the frozen fields and the vault
    ledger inequalities, for every offer count, mode and matcher program, and keeps `opKept` and `InsRel`. -/
theorem tradeWithMatcher_both (w : TypedWorld) : HandlerBoth InsRel w .tradeWithMatcher := by
  intro c metas sg ix hCpi post hB hInv hPol _ _ run scope
  obtain ⟨k, mktArr, ctxBuf, sP, sC, M⟩ := twm_mid w hB hInv hPol run
  obtain ⟨seq, pidPtr, ixPtr, after, trail, tail⟩ := M.run
  obtain ⟨mc, hMc, notPid⟩ := M.mc
  obtain ⟨g0, g1, g2, g3, g4⟩ := M.geo
  have l6 := M.l6
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp M.hk
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  let b : TxSlotBundle c metas sg ix w.progId metas.length := fullB hB w.progId
  have qf (m : Ptr) (hm : ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat)) :
      QF (quad (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) m) := by
    obtain ⟨j, hj, rfl⟩ := hm
    obtain ⟨_, o, -⟩ := M.mkt j hj
    have q := Owned.quad M.dex M.tk M.lp o (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 by decide))
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 3 by decide)) (Fin.ne_of_val_ne (show 0 ≠ 6 + j.toNat by omega))
      (Fin.ne_of_val_ne (show 6 + j.toNat ≠ 1 by omega)) (Fin.ne_of_val_ne (show 6 + j.toNat ≠ 3 by omega))
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 3 by decide))
    exact q
  have sep (m m' : Ptr) (hm : ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat))
      (hm' : ∃ j : UInt64, j < k ∧ m' = b.dataPtr (6 + j.toNat)) (ne : m ≠ m') :
      spansDisjoint m Market.size m' Market.size := by
    obtain ⟨j, hj, rfl⟩ := hm
    obtain ⟨j', hj', rfl⟩ := hm'
    obtain ⟨_, o, -⟩ := M.mkt j hj
    obtain ⟨_, o', -⟩ := M.mkt j' hj'
    have d := o.disj o' fun e => ne (by rw [show 6 + j.toNat = 6 + j'.toNat from congrArg Fin.val e])
    exact d
  obtain ⟨R, BR, fr, magic⟩ := tail_rel qf sep g0 g1 g2 g3 M.hk (fun j hj => by
    obtain ⟨_, -, cell⟩ := M.mkt j hj
    have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
    have ja := cell_toNat (arr := mktArr) j8 (by omega)
    have : (8 : UInt64).toNat = 8 := rfl
    exact ⟨j, hj, by
      rw [readU64_eq_of_memEqRange (s1 := sC) (s2 := sP) (by omega) fun _ hx =>
        M.stk _ (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega)), cell]
      rfl⟩) tail
  have unch {i : Fin metas.length} {sz : UInt64} {mg : UInt32} (o : Owned b i sz mg) (ne : i.val ≠ 5) :
      AccMemUnchanged b.sPre sC (b.dataPtr i.val) sz := fun x hx =>
    (M.agP x (Nat.le_trans o.valid.1 hx.1)).symm.trans (o.unch (M.oth i o.nd ne) x hx)
  have rel (i : Fin metas.length) (hi : ∃ j : UInt64, j < k ∧ i.val = 6 + j.toNat) :
      TR (quad (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) (b.dataPtr i.val)) b.sPre post := by
    obtain ⟨j, hj, e⟩ := hi
    obtain ⟨_, o, -⟩ := M.mkt j hj
    rw [e]
    have uD := unch M.dex (show (0 : Nat) ≠ 5 by decide)
    have uT := unch M.tk (show (1 : Nat) ≠ 5 by decide)
    have uL := unch M.lp (show (3 : Nat) ≠ 5 by decide)
    have uM := unch o (show 6 + j.toNat ≠ 5 by omega)
    have pre := TA.ofUnch (qf _ ⟨j, hj, rfl⟩) uD uM (fun x => by
      cases x
      · exact uL
      · exact uT) (show sC.stackSp.toNat ≤ STACK_MEM_HI.toNat by omega)
    exact pre.toTR.trans (R _ ⟨j, hj, rfl⟩)
  have loop {x : Ptr} (lw : LoopW (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3)
      (fun m => ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat)) x) :
      ∃ (i : Fin metas.length) (sz : UInt64) (mg : UInt32), Owned b i sz mg ∧ i.val ∈ offered k ∧ i.val ≠ 5 ∧
        inSpan (b.dataPtr i.val) sz x := by
    obtain ⟨m, ⟨j, hj, rfl⟩, cw⟩ := lw
    obtain ⟨_, o, -⟩ := M.mkt j hj
    have jk := UInt64.lt_iff_toNat_lt.mp hj
    rcases callW_spans (qf _ ⟨j, hj, rfl⟩) cw with h | h | h | h
    · exact ⟨_, _, _, o, by simp [offered, jk], show 6 + j.toNat ≠ 5 by omega, h⟩
    · exact ⟨_, _, _, M.dex, by simp [offered], show (0 : Nat) ≠ 5 by decide, h⟩
    · exact ⟨_, _, _, M.tk, by simp [offered], show (1 : Nat) ≠ 5 by decide, h⟩
    · exact ⟨_, _, _, M.lp, by simp [offered], show (3 : Nat) ≠ 5 by decide, h⟩
  have mem : MemStackOr b.sPre post fun x => b.inDirtySlots [5] x ∨ b.inDirtyDataSlots (offered k) x := fun x hx =>
    have hi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun lt => hx (.inl lt)
    (fr x hi fun lw => let ⟨i, _, _, o, hi', _, h⟩ := loop lw
      hx (.inr (.inr ⟨i, hi', o.nd, o.is.2.1.symm ▸ ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_add_right _ _) _)⟩⟩))).trans ((M.acc x fun h => hx (h.imp_right .inl)).trans (M.agP x hi))
  have hData (i : Fin metas.length) (hi : i.val ∈ offered k) : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨
      i = ⟨3, by omega⟩ ∨ ∃ j : UInt64, j < k ∧ i.val = 6 + j.toNat := by
    simp only [offered, List.mem_cons, List.mem_map, List.mem_range] at hi
    rcases hi with h | h | h | ⟨n, hn, h⟩
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · have := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hn (Nat.le_trans k8 (by decide)))
      exact .inr (.inr (.inr ⟨UInt64.ofNat n, UInt64.lt_iff_toNat_lt.mpr (by omega), by omega⟩))
  have ctxPost (a' : ChainAcct) (hp : (commitTx c metas sg post).accts (b.key ⟨5, by omega⟩) = some a') :
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    refine (Nat.lt_or_ge _ _).imp_right fun ge => ?_
    have : (4 : UInt64).toNat = 4 := rfl
    have v5 : SpanValid (b.dataPtr 5) 4 := M.v5
    have := v5.2
    refine (rb_u32_of_mem (ba := a'.data) (s := post) (p := b.dataPtr 5) (sz := 4) (off := 0) (fun n hn =>
      commitTx_slot_readU8 c metas sg post (j := 5) (by omega) rfl (by simpa [b, fullB] using M.nd5) M.wr5 hp n
        (by omega)) v5 (by decide)).trans ((congrArg post.readU32 (UInt64.add_zero _)).trans ?_)
    have keep := readU32_eq_of_memEqRange (by omega) fun x hx =>
      fr x (Nat.le_trans v5.1 hx.1) fun lw => by
        obtain ⟨i, sz, mg, o, -, ne, ox⟩ := loop lw
        have d := b.lift_disj_data (i := i) (j := ⟨5, by omega⟩) (szJ := 4) (Fin.ne_of_val_ne ne) o.nd M.nd5
          (Nat.le_of_eq o.is.2.1.symm) M.sz5
        unfold spansDisjoint at d
        unfold inSpan at hx ox
        simp only [UInt64.reduceToNat] at d hx
        omega
    exact keep.trans ((congrArg sC.readU32 (UInt64.add_zero _)).symm.trans magic)
  obtain ⟨h6, -⟩ := M.mkt 0 (UInt64.lt_iff_toNat_lt.mpr (UInt64.le_iff_toNat_le.mp M.k1))
  exact matcherStep hInv scope.funds.existing (b := b) (iD := ⟨0, by omega⟩) (iT := ⟨1, by omega⟩) (iL := ⟨3, by omega⟩)
    (iC := ⟨5, by omega⟩) (mk := fun i => ∃ j : UInt64, j < k ∧ i.val = 6 + j.toNat) M.dex M.tk M.lp
    (fun i ⟨j, hj, e⟩ => by
      obtain ⟨h, o, -⟩ := M.mkt j hj
      have ei : i = ⟨6 + j.toNat, h⟩ := Fin.ext e
      rw [ei]
      exact o) (i0 := ⟨6, by omega⟩) ⟨0, M.k1, rfl⟩
    (fun _ hk => hk.elim (· ▸ .inr (.inl rfl)) (·.elim (· ▸ .inr (.inr rfl)) (· ▸ .inl rfl))) rel
    (fun i ⟨j, hj, e⟩ => by
      obtain ⟨_, o, -⟩ := M.mkt j hj
      rw [e]
      have uM := Market.read_eq_of_mem_agree o.valid (unch o (show 6 + j.toNat ≠ 5 by omega))
      exact uM ▸ BR _ ⟨j, hj, rfl⟩)
    mem hData M.ctxKey hMc notPid ctxPost

/-- Taker/LP/matcher authorization enforced by Core Op 23 (`TradeWithMatcher`). -/
def MatcherAuth (pid : Pubkey) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey) : Prop :=
  slotKey ms 2 ∈ sg ∧ (∃ p, c.accts (slotKey ms 1) = some p ∧ p.owner = pid ∧ (pflOf p).owner = slotKey ms 2) ∧
  (∃ p, c.accts (slotKey ms 3) = some p ∧ p.owner = pid ∧ (pflOf p).matcherCtx = slotKey ms 5 ∧
    (pflOf p).matcherCtx ≠ Pubkey.zero) ∧ (∃ m, c.accts (slotKey ms 4) = some m ∧ m.executable = true) ∧
  slotKey ms 4 ≠ pid ∧ (∃ x, c.accts (slotKey ms 5) = some x ∧ x.owner = slotKey ms 4)

/-- Compiled `tradeWithMatcherEntry` (`Op 23`) enforces `MatcherAuth` on success. -/
theorem tradeWithMatcher_auth_spec {pid : Pubkey} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hB : AgaveTxBounds c ms sg ix)
    (hRun : tradeWithMatcherEntry ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () t) :
    MatcherAuth pid c ms sg := by
  obtain ⟨b, -, -, -, hSig, ⟨tA, htA, htO, htR⟩, ⟨lA, hlA, hlO, hlR, hNz⟩, ⟨mA, hmA, hmEx⟩,
    hNe, ⟨xA, hxA, hxO⟩, -⟩ := tradeWithMatcherEntry_auth_spec hB hCpi hRun
  have s1 : slotKey ms 1 = b.key 1 := slotKey_eq b (i := 1)
  have s2 : slotKey ms 2 = b.key 2 := slotKey_eq b (i := 2)
  have s3 : slotKey ms 3 = b.key 3 := slotKey_eq b (i := 3)
  have s4 : slotKey ms 4 = b.key 4 := slotKey_eq b (i := 4)
  have s5 : slotKey ms 5 = b.key 5 := slotKey_eq b (i := 5)
  unfold MatcherAuth
  rw [s1, s2, s3, s4, s5]
  exact ⟨hSig, ⟨tA, htA, htO, htR⟩, ⟨lA, hlA, hlO, hlR, hNz⟩, ⟨mA, hmA, hmEx⟩, hNe, ⟨xA, hxA, hxO⟩⟩

end Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher."
