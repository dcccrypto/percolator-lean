import Percolator.Oracles.Proofs.EwmaCrankPlan
import Percolator.Oracles.Proofs.FeedBounds
import LeanSVM.Verify.HandlerMeets
import Percolator.Oracles.Audit.EwmaCrankProgram
import Percolator.EwmaOracle
import LeanSVM.Verify.TransactionKept

/-! What one successful crank did to the chain, for any way of reading the price. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord LeanSVM.Verify.DslPdaQuery
open Percolator Percolator.EwmaOracle
open Percolator.Oracle Percolator.OracleAdapter

variable (read : UInt64 → Query (Fin 5) 2 CrankView)

def cfgSpec : AccountSpec (Fin 5) where
  writable := true
  owner := .program
  minSize := Rec.Oracle.size
  exactSize := some Rec.Oracle.size
  tag := some (0, MAGIC_EWMA_ORACLE)

theorem safe (now : UInt64) : (crank read now).toUpdateN.Safe := by
  refine (crank read now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => cfgSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [crank, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_cons,
    List.not_mem_nil, or_false]
  intro f hf
  rcases hf with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [cfgSpec]
    decide

theorem sized : Handler.WellSized updateOracleCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_,
    fun _ h => by cases h⟩
  · change 18 ≤ 24
    decide
  · change 40 + 72 * 2 ≤ 184
    decide
  · change STACK_MEM_LO.toNat + 24 + 72 + 184 ≤ (STACK_MEM_HI - 40).toNat
    decide

example (input : Ptr) : crankPyth input = Handler.entryTimed
    (fun now => crank (pythRead now.unixTime) now.slot) Handler.getClockNow PErr.aliasedAccounts input := rfl

example (input : Ptr) :
    crankCustom input = Handler.entry (crank customRead) getClockSlot PErr.aliasedAccounts input := rfl
example (input : Ptr) :
    crankSettling input = Handler.entry (crank settlingRead) getClockSlot PErr.aliasedAccounts input := rfl
example (input : Ptr) :
    crankChainlink input = Handler.entry (crank chainlinkRead) getClockSlot PErr.aliasedAccounts input := rfl
example (input : Ptr) :
    crankSwitchboard input = Handler.entry (crank switchboardRead) getClockSlot PErr.aliasedAccounts input := rfl

theorem custom_bounded (now : UInt64) : (crank customRead now).toUpdateN.Bounded := by
  refine (crank customRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (customRead now).bounded x
  unfold customRead crankViewQ crankStateQ crankCfgQ crankMktQ liveFeedQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.customQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem chainlink_bounded (now : UInt64) : (crank chainlinkRead now).toUpdateN.Bounded := by
  refine (crank chainlinkRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (chainlinkRead now).bounded x
  unfold chainlinkRead crankViewQ crankStateQ crankCfgQ crankMktQ liveFeedQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.chainlinkQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)
theorem switchboard_bounded (now : UInt64) : (crank switchboardRead now).toUpdateN.Bounded := by
  refine (crank switchboardRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (switchboardRead now).bounded x
  unfold switchboardRead crankViewQ crankStateQ crankCfgQ crankMktQ liveFeedQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.switchboardQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem pyth_bounded (ts now : UInt64) : (crank (pythRead ts) now).toUpdateN.Bounded := by
  refine (crank (pythRead ts) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  have feed : ∀ (pin : Bool) (now ts maxAge : UInt64),
      (quoteOf (l := 2) true ⟨now, ts⟩ maxAge
        (seePyth (2 : Fin 5) · pin (.field 0 Rec.Oracle.liveFeedIdOff))).bounded x :=
    fun _ _ _ _ => FeedBounds.pythQuote_bounded _ _ _ _ _ _
      (show (Query.Key.field (0 : Fin 5) Rec.Oracle.liveFeedIdOff).fits x from cfg.fits (by decide) (by decide))
  change (pythRead ts now).bounded x
  unfold pythRead crankViewQ crankStateQ crankCfgQ crankMktQ liveFeedQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, feed]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem settling_bounded (now : UInt64) : (crank settlingRead now).toUpdateN.Bounded := by
  refine (crank settlingRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (settlingRead now).bounded x
  unfold settlingRead crankViewQ crankStateQ crankCfgQ crankMktQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

/-- One successful crank, whatever reads the price: the checks passed, `crankPlan` decided, Core
got exactly one `UpdateOracle` with that price, and the four config words hold the result. -/
theorem crank_ran {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (bounded : (crank read c.slot).toUpdateN.Bounded)
    (success : RanCalling (Handler.entry (crank read) getClockSlot PErr.aliasedAccounts)
      c ms sg ix pid c' calls) :
    ∃ count : 5 ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex 5 count) 5
      ∃ (v : CrankView) (o : CrankOut) (made : CpiCall),
        Saw x c ms sg ix pid ∧
        (∀ p ∈ (crank read c.slot).specs, p.2.Sat x p.1) ∧
        (read c.slot).eval x = .ok v ∧
        (crankPlan ⟨v.state, v.cfg, v.mkt, c.slot, v.feed⟩).eval = .ok o ∧
        calls = [made] ∧
        made.Is (x.key 4) [(x.key 1, true, false), (x.key 3, false, true)]
          (IxBytes.u8 IxOp.updateOracle
            (IxBytes.u64 o.mark (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil)))).toBytes ∧
        WroteBut c c' pid
          [(x.key 0, ((crank read c.slot).fields 0 v c.slot o).words)]
          [x.key 1] := by
  obtain ⟨count, v, o, saw, sat, inner, computed, _, called, wrote, _⟩ :=
    Handler.ran_call (crank read) (safe read _) bounded (spec := updateOracleCall)
      (when_ := fun _ _ _ => true) sized (fun a slot new p => rfl) bounds success
  obtain ⟨made, one, is⟩ := called
  exact ⟨count, v, o, made, saw, sat, inner, computed, one, is, wrote⟩

/-! ### From the program's entry point to the crank of one kind -/

open LeanSVM.Verify.CheckedDispatch LeanSVM.Input HandlerContract ConstructiveChainAuto


def rows : OpcodeRows := [(0, Percolator.EwmaOracle.init), (1, handleCrank), (2, handleTriggerSettle)]

theorem dispatch_eq : dispatch = dispatchRows rows PErr.invalidInstruction :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- A successful `[1, kind]` ran the entry of that kind. -/
theorem kind_row {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (run : handleCrank ACC_MEM_LO st = .ok () post) :
    2 ≤ ix.size ∧ ∃ h, (byteArrayRead ix 1, h) ∈
        [(FEED_CUSTOM, crankCustom), (FEED_PYTH_V2, crankPyth),
            (FEED_CHAINLINK, crankChainlink), (FEED_SWITCHBOARD,
            crankSwitchboard), (KIND_SETTLING, crankSettling)] ∧
      h ACC_MEM_LO st = .ok () post := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  unfold handleCrank at run
  obtain ⟨⟨n, acc, slice, prog⟩, t, parse, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  rw [valid.parseIxOnly_valid] at parse
  cases parse
  dsimp only at run
  obtain ⟨_, t, enough, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨check, same2⟩ := (require_ok_iff ..).mp enough
  rw [same2] at run
  have short := bounds.2.2
  have long : 2 ≤ ix.size := by
    have h := of_decide_eq_true check
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  obtain ⟨kind, t', load, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  have byte : SvmState.readU8 st (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 := by
    have h := serializeTx_ix_byte c ms sg ix pid short long
    exact (congrFun same _).trans h
  change SvmStep.ok (SvmState.readU8 st (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)) st
    = .ok kind t' at load
  rw [byte] at load
  cases load
  have chosen : selectOp
      [(FEED_CUSTOM, crankCustom),
       (FEED_PYTH_V2, crankPyth), (FEED_CHAINLINK, crankChainlink),
           (FEED_SWITCHBOARD, crankSwitchboard), (KIND_SETTLING, crankSettling)]
      Percolator.OracleAdapter.OErr.badFeedFormat (byteArrayRead ix 1) ACC_MEM_LO st = .ok () post := run
  exact ⟨long, (selectOp_iff (by decide)).mp chosen⟩

/-- A successful `[1, kind]` of the program ran the entry that the table names for `kind`. -/
theorem route {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} {k : UInt8} {entry : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling dispatch c ms sg ix pid c' calls) (op : byteArrayRead ix 0 = 1)
    (kind : byteArrayRead ix 1 = k)
    (row : (k, entry) ∈ [(FEED_CUSTOM, crankCustom),
      (FEED_PYTH_V2, crankPyth), (FEED_CHAINLINK, crankChainlink),
          (FEED_SWITCHBOARD, crankSwitchboard), (KIND_SETTLING, crankSettling)]) :
    RanCalling entry c ms sg ix pid c' calls := by
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
      recorded⟩ :=
    success
  rw [dispatch_eq] at run
  obtain ⟨_, h, member, done⟩ := dispatchRows_row bounds same run (by decide)
  rw [op] at member
  have : h = handleCrank := by simpa [rows] using member
  subst this
  obtain ⟨_, h', member, ran⟩ := kind_row bounds same done
  rw [kind] at member
  have unique : ([(FEED_CUSTOM, crankCustom),
      (FEED_PYTH_V2, crankPyth), (FEED_CHAINLINK, crankChainlink),
          (FEED_SWITCHBOARD, crankSwitchboard),
      (KIND_SETTLING, crankSettling)].map Prod.fst).Nodup := by decide
  have : h' = entry := by
    have eq : ∀ (l : List (UInt8 × (Ptr → SolanaM Unit))), (l.map Prod.fst).Nodup →
        ∀ a b, (k, a) ∈ l → (k, b) ∈ l → a = b := by
      intro l
      induction l with
      | nil => intro _ a b m; cases m
      | cons r l ih =>
        intro nd a b ma mb
        obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
        rcases List.mem_cons.mp ma with ea | ma <;> rcases List.mem_cons.mp mb with eb | mb
        · exact congrArg Prod.snd (ea.trans eb.symm)
        · exact absurd (List.mem_map.mpr ⟨_, mb, by rw [← ea]⟩) fresh
        · exact absurd (List.mem_map.mpr ⟨_, ma, by rw [← eb]⟩) fresh
        · exact ih tail a b ma mb
    exact eq _ unique h' entry member row
  subst this
  exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, ran, rfl, recorded⟩

/-! ### The sentences -/

open Percolator.Oracles.Proofs
open Percolator.Oracles.Audit.EwmaCrankProgram

/-- What the checks shared by all kinds say about an accepted read. -/
theorem view_ok {x : Inputs (Fin 5)} {st : UInt8}
    {quote : CrankCfg → Query (Fin 5) 2 Quote} {v : CrankView}
    (h : (crankViewQ st quote).eval x = .ok v) :
    byteArrayRead (x.acct 0).data Rec.Oracle.stateOff.toNat = st ∧
    x.key 4 = (Key.field 0 Rec.Oracle.percProgOff).get x ∧
    x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x ∧
    (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
    byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.marketIdOff.toNat =
      byteArrayReadU64 (x.acct 0).data Rec.Oracle.marketIdOff.toNat ∧
    v.state = st ∧ v.word0 = byteArrayReadU64 (x.acct 0).data 0 ∧
    v.cfg = cfgOf (x.acct 0).data ∧ v.mkt = mktOf (x.acct 1).data ∧
    (quote v.cfg).eval x = .ok v.feed := by
  unfold crankViewQ crankStateQ crankCfgQ crankMktQ at h
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
  obtain ⟨⟨h1, h2, h3, hd, hm⟩, q, hq, rfl⟩ := h
  exact ⟨h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true hd, hm, rfl, rfl, rfl, rfl, hq⟩

theorem cranked {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} {st : UInt8}
    {quote : UInt64 → CrankCfg → Query (Fin 5) 2 Quote}
    {quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop}
    (bounds : AgaveTxBounds c ms sg ix)
    (bounded : (crank (fun now => crankViewQ st (quote now)) c.slot).toUpdateN.Bounded)
    (means : ∀ x q, (quote c.slot (cfgOf (x.acct 0).data)).eval x = .ok q →
      quoted x ⟨c.slot, c.unixTimestamp⟩ (cfgOf (x.acct 0).data) q)
    (success : RanCalling (Handler.entry (crank (fun now => crankViewQ st (quote now))) getClockSlot
      PErr.aliasedAccounts) c ms sg ix pid c' calls) :
    Cranked st quoted c c' ms sg ix pid calls := by
  obtain ⟨count, v, o, made, saw, sat, inner, computed, one, is, wrote⟩ :=
    crank_ran _ bounds bounded success
  obtain ⟨h1, h2, h3, hd, hm, h4, h5, h6, h7, h8⟩ := view_ok inner
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  have owner : (_ : ChainAcct).owner = pid := cfg.owner.trans saw.program
  refine ⟨_, saw, owner, cfg.writable rfl, cfg.exactSize _ rfl, cfg.tag _ _ rfl, h1, h2, h3, hd, hm,
    mkt.owner, mkt.exactSize _ rfl, mkt.tag _ _ rfl, v.feed, o, made, ?_, ?_, one, is, ?_⟩
  · rw [← h6]
    exact h6 ▸ means _ _ (h6 ▸ h8)
  · rw [h4, h6, h7] at computed
    exact computed
  · unfold written
    rw [← h5, ← h4]
    exact wrote

/-- What `quoteOf` accepts is what the page's `Quoted` says, about the reading it was given. -/
theorem quoted {n l : Nat} {see : Now → Query (Fin n) l Seen} {pyth : Bool} {now : Now}
    {maxAge : UInt64} {x : Query.Inputs (Fin n)} {q : Quote}
    (h : (quoteOf pyth now maxAge see).eval x = .ok q) :
    ∃ s, (see now).eval x = .ok s ∧ Quoted pyth s now maxAge q := by
  unfold quoteOf at h
  svm_query_ok [Nat.add_zero] at h
  obtain ⟨s, read, formed, sound, rfl⟩ := h
  refine ⟨s, read, formed, Bool.and_eq_true_iff, fun fresh => ?_, rfl, rfl⟩
  rw [show (s.dated && freshAt pyth now s.time maxAge) = true from fresh] at sound
  simpa only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] using sound

/-- The other way: a reading that the page accepts is what `quoteOf` returns. -/
theorem quoted_eval {n l : Nat} {see : Now → Query (Fin n) l Seen} {pyth : Bool}
    {now : Now} {maxAge : UInt64} {x : Query.Inputs (Fin n)} {q : Quote}
    (h : ∃ s, (see now).eval x = .ok s ∧ Quoted pyth s now maxAge q) :
    (quoteOf pyth now maxAge see).eval x = .ok q := by
  obtain ⟨s, read, formed, fresh, fits, price, conf⟩ := h
  unfold quoteOf
  refine Query.query_bind.mpr ⟨s, read, ?_⟩
  have same : q.fresh = (s.dated && freshAt pyth now s.time maxAge) :=
    Bool.eq_iff_iff.mpr (fresh.trans Bool.and_eq_true_iff.symm)
  have sound : (!(s.dated && freshAt pyth now s.time maxAge) ||
      (decide (s.price > 0) && decide (s.price ≤ Percolator.MAX_PRICE))) = true := by
    rw [← same]
    cases f : q.fresh
    · rfl
    · have := fits f
      rw [price] at this
      simp [this.1, this.2]
  refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr formed, ?_⟩
  refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr sound, ?_⟩
  rw [← same, ← price, ← conf]
  rfl

theorem custom : CrankOfKind FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM) := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine cranked (quote := fun now cfg => do
      liveFeedQ FEED_CUSTOM
      quoteOf false ⟨now, 0⟩ cfg.maxAge (seeCustom (2 : Fin 5))) bounds (custom_bounded _)
    (fun x q h => ?_)
    (route (entry := crankCustom) bounds success op kind (List.Mem.head _))
  svm_query_ok [liveFeedQ] at h
  exact ⟨⟨h.1.1, of_decide_eq_true h.1.2.1, of_decide_eq_true h.1.2.2⟩, quoted h.2⟩

theorem pyth : CrankOfKind FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2) := by
  intro c c' ms sg ix pid calls bounds success op kind
  have timed := Handler.untimed (fun now => crank (pythRead now.unixTime) now.slot) bounds
    (route (entry := crankPyth) bounds success op kind (List.Mem.tail _ (List.Mem.head _)))
  refine cranked (quote := fun now cfg => do
      liveFeedQ FEED_PYTH_V2
      let flags ← Query.byte 0 Rec.Oracle.flagsOff
      quoteOf true ⟨now, c.unixTimestamp⟩ cfg.maxAge
        (seePyth (2 : Fin 5) · ((flags &&& FLAG_PIN_LIVE_FID) != 0) (.field 0 Rec.Oracle.liveFeedIdOff))) bounds
    (pyth_bounded _ _)
    (fun x q h => ?_) timed
  svm_query_ok [liveFeedQ] at h
  exact ⟨⟨h.1.1, of_decide_eq_true h.1.2.1, of_decide_eq_true h.1.2.2⟩, quoted h.2⟩

theorem chainlink :
    CrankOfKind FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK) := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine cranked (quote := fun now cfg => do
      liveFeedQ FEED_CHAINLINK
      quoteOf false ⟨now, 0⟩ cfg.maxAge (seeChainlink (2 : Fin 5))) bounds (chainlink_bounded _)
    (fun x q h => ?_) (route (entry := crankChainlink) bounds success op kind (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))
  svm_query_ok [liveFeedQ] at h
  exact ⟨⟨h.1.1, of_decide_eq_true h.1.2.1, of_decide_eq_true h.1.2.2⟩, quoted h.2⟩

theorem switchboard :
    CrankOfKind FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD) := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine cranked (quote := fun now cfg => do
      liveFeedQ FEED_SWITCHBOARD
      quoteOf false ⟨now, 0⟩ cfg.maxAge (seeSwitchboard (2 : Fin 5))) bounds (switchboard_bounded _)
    (fun x q h => ?_) (route (entry := crankSwitchboard) bounds success op kind (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _)))))
  svm_query_ok [liveFeedQ] at h
  exact ⟨⟨h.1.1, of_decide_eq_true h.1.2.1, of_decide_eq_true h.1.2.2⟩, quoted h.2⟩

theorem settling : CrankOfKind KIND_SETTLING STATE_SETTLING NoQuote := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine cranked (quote := fun _ _ => Query.pure ⟨false, 0, 0⟩) bounds (settling_bounded _)
    (fun x q h => ?_) (route (entry := crankSettling) bounds success op kind (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  cases h
  rfl

theorem onlyKinds : OnlyKinds := by
  intro c c' ms sg ix pid calls bounds success op
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
      recorded⟩ :=
    success
  rw [dispatch_eq] at run
  obtain ⟨_, h, member, done⟩ := dispatchRows_row bounds same run (by decide)
  rw [op] at member
  have : h = handleCrank := by simpa [rows] using member
  subst this
  obtain ⟨long, _, member, _⟩ := kind_row bounds same done
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  refine ⟨long, ?_⟩
  rcases member with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inr (.inr e)))

/-- Who signs, for a crank that reads the price with `quote`. -/
theorem signers_of {st : UInt8} {quote : UInt64 → CrankCfg → Query (Fin 5) 2 Quote}
    {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall}
    (bounds : AgaveTxBounds c ms sg ix)
    (bounded : (crank (fun now => crankViewQ st (quote now)) c.slot).toUpdateN.Bounded)
    (success : RanCalling (Handler.entry (crank (fun now => crankViewQ st (quote now))) getClockSlot
      PErr.aliasedAccounts) c ms sg ix pid c' calls) :
    ∃ x : Query.Inputs (Fin 5), Saw x c ms sg ix pid ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true →
        key ∈ sg ∨
          pdaMatchesBytes (keySeeds TAG_EWMA_AUTH (x.key 0) (cfgOf (x.acct 0).data).bump) pid key = true := by
  obtain ⟨count, v, _, _, saw, _, inner, _⟩ := crank_ran _ bounds bounded success
  obtain ⟨_, v', _, inner', _, signs⟩ :=
    Handler.ran_call_signers (crank _) (safe _ _) bounded (spec := updateOracleCall)
      (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) rfl (j := 0) (tag := TAG_EWMA_AUTH)
      (bump := fun a _ _ => a.cfg.bump) (fun _ _ _ => rfl) bounds success
  obtain rfl : v = v' := Except.ok.inj (inner.symm.trans inner')
  refine ⟨_, saw, fun made listed key writable signed => ?_⟩
  have who := signs made listed key writable signed
  rw [(view_ok inner).2.2.2.2.2.2.2.1] at who
  exact who

theorem signsOnlyAsItself : SignsOnlyAsItself := by
  intro c c' ms sg ix pid calls bounds success op
  rcases (onlyKinds c c' ms sg ix pid calls bounds success op).2 with kind | kind | kind | kind | kind
  · exact signers_of (st := STATE_LIVE) (quote := fun now cfg => do
        liveFeedQ FEED_CUSTOM
        quoteOf false ⟨now, 0⟩ cfg.maxAge (seeCustom (2 : Fin 5))) bounds (custom_bounded _)
      (route (entry := crankCustom) bounds success op kind (List.Mem.head _))
  · have timed := Handler.untimed (fun now => crank (pythRead now.unixTime) now.slot) bounds
      (route (entry := crankPyth) bounds success op kind (List.Mem.tail _ (List.Mem.head _)))
    exact signers_of (st := STATE_LIVE) (quote := fun now cfg => do
        liveFeedQ FEED_PYTH_V2
        let flags ← Query.byte 0 Rec.Oracle.flagsOff
        quoteOf true ⟨now, c.unixTimestamp⟩ cfg.maxAge
          (seePyth (2 : Fin 5) · ((flags &&& FLAG_PIN_LIVE_FID) != 0) (.field 0 Rec.Oracle.liveFeedIdOff))) bounds
      (pyth_bounded _ _) timed
  · exact signers_of (st := STATE_LIVE) (quote := fun now cfg => do
        liveFeedQ FEED_CHAINLINK
        quoteOf false ⟨now, 0⟩ cfg.maxAge (seeChainlink (2 : Fin 5))) bounds (chainlink_bounded _)
      (route (entry := crankChainlink) bounds success op kind (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · exact signers_of (st := STATE_LIVE) (quote := fun now cfg => do
        liveFeedQ FEED_SWITCHBOARD
        quoteOf false ⟨now, 0⟩ cfg.maxAge (seeSwitchboard (2 : Fin 5))) bounds (switchboard_bounded _)
      (route (entry := crankSwitchboard) bounds success op kind
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  · exact signers_of (st := STATE_SETTLING) (quote := fun _ _ => Query.pure ⟨false, 0, 0⟩) bounds
      (settling_bounded _) (route (entry := crankSettling) bounds success op kind
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

theorem crankProgram : CrankProgram :=
  { custom, pyth, chainlink, switchboard, settling, onlyKinds, signsOnlyAsItself }

end Percolator.Oracles.Proofs.EwmaCrankProgram
