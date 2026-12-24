import Percolator.Oracles.Audit.EwmaSettle
import Percolator.Oracles.Proofs.EwmaCrankProgram
import Percolator.Oracles.Proofs.EwmaCrankPlan
import Percolator.Oracles.Proofs.FeedBounds

/-!
# Percolator.Oracles.Proofs.EwmaSettle

`Settled` from `Handler.ran`.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaSettle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle
open LeanSVM.Verify.CheckedDispatch LeanSVM.Input HandlerContract ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler HandlerContract
open Percolator.Oracles.Proofs
open Percolator.Oracles.Audit.EwmaSettle
open Percolator.Oracles.Proofs.EwmaCrankProgram (quoted)
open Percolator.Oracle Percolator.OracleAdapter

example (input : Ptr) :
    settleCustom input = Handler.entry (settle settleCustomRead) getClockSlot PErr.aliasedAccounts input := rfl

example (input : Ptr) :
    settleChainlink input =
      Handler.entry (settle settleChainlinkRead) getClockSlot PErr.aliasedAccounts input := rfl

example (input : Ptr) :
    settleSwitchboard input =
      Handler.entry (settle settleSwitchboardRead) getClockSlot PErr.aliasedAccounts input := rfl

example (input : Ptr) : settlePyth input = Handler.entryTimed
    (fun now => settle (settlePythRead now.unixTime) now.slot) Handler.getClockNow PErr.aliasedAccounts
    input := rfl

variable {read : UInt64 → Query (Fin 4) 2 SettleView}

def cfgSpec : AccountSpec (Fin 4) :=
  { writable := true, owner := .program, minSize := Rec.Oracle.size,
    exactSize := some Rec.Oracle.size, tag := some (0, MAGIC_EWMA_ORACLE) }

theorem safe (now : UInt64) : (settle read now).toUpdateN.Safe := by
  refine (settle read now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => cfgSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [settle, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_cons,
    List.not_mem_nil, or_false]
  intro f hf
  rcases hf with rfl | rfl
  all_goals
    dsimp only [cfgSpec]
    decide

theorem custom_bounded (now : UInt64) : (settle (settleCustomRead) now).toUpdateN.Bounded := by
  refine (settle (settleCustomRead) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (settleCustomRead now).bounded x
  unfold settleCustomRead settleStateQ settleFeedQ settleTailQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.customQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem chainlink_bounded (now : UInt64) : (settle (settleChainlinkRead) now).toUpdateN.Bounded := by
  refine (settle (settleChainlinkRead) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (settleChainlinkRead now).bounded x
  unfold settleChainlinkRead settleStateQ settleFeedQ settleTailQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.chainlinkQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)
theorem switchboard_bounded (now : UInt64) : (settle (settleSwitchboardRead) now).toUpdateN.Bounded := by
  refine (settle (settleSwitchboardRead) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (settleSwitchboardRead now).bounded x
  unfold settleSwitchboardRead settleStateQ settleFeedQ settleTailQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.switchboardQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem pyth_bounded (ts now : UInt64) : (settle (settlePythRead ts) now).toUpdateN.Bounded := by
  refine (settle (settlePythRead ts) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  have feed : ∀ (pin : Bool) (now ts maxAge : UInt64),
      (quoteOf (l := 2) true ⟨now, ts⟩ maxAge
        (seePyth (2 : Fin 4) · pin (.field 0 Rec.Oracle.settleFeedIdOff))).bounded x :=
    fun _ _ _ _ => FeedBounds.pythQuote_bounded _ _ _ _ _ _
      (show (Query.Key.field (0 : Fin 4) Rec.Oracle.settleFeedIdOff).fits x from cfg.fits (by decide) (by decide))
  change (settlePythRead ts now).bounded x
  unfold settlePythRead settleStateQ settleFeedQ settleTailQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, feed]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)
    | exact Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (FeedBounds.pythQuote_long x 2 (by assumption)))

/-- A successful run of a settle handler: the checks passed, `settlePlan` accepted, the two words
were written and nothing else happened. -/
theorem settle_ran {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (bounded : (settle read c.slot).toUpdateN.Bounded)
    (success : RanCalling (Handler.entry (settle read) getClockSlot PErr.aliasedAccounts)
      c ms sg ix pid c' calls) :
    ∃ count : 4 ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex 4 count) 4
      ∃ (v : SettleView) (done : Bool),
        Saw x c ms sg ix pid ∧
        (∀ p ∈ (settle read c.slot).specs, p.2.Sat x p.1) ∧
        (read c.slot).eval x = .ok v ∧
        (settlePlan v).eval = .ok done ∧
        calls = [] ∧
        Wrote c c' pid [(x.key 0, ((settle read c.slot).fields 0 v c.slot done).words)] := by
  obtain ⟨count, v, done, b, before, after, saw, sat, inner, computed, _, _, _, _, _, noCalls, _, _,
    _, _, _, wrote, stepped, accts, slot, called⟩ := Handler.ran (settle read) (safe _) bounded bounds success
  cases stepped
  refine ⟨count, v, done, saw, sat, inner, computed, ?_, ?_⟩
  · rw [called, noCalls]
  · exact { wrote with
      written := fun p h a found => (accts _).trans (wrote.written p h a found)
      kept := fun k a found h => (accts _).trans (wrote.kept k a found h)
      others := fun k h => by
        have := wrote.others k h
        unfold Chain.acctOrEmpty at this ⊢
        rw [accts]
        exact this
      slot := slot }

theorem plan_ok {v : SettleView} {done : Bool} (h : (settlePlan v).eval = .ok done) :
    v.quote.price.toNat * v.maxConf.toNat / 10000 < 2 ^ 64 ∧
    v.quote.conf.toNat ≤ v.quote.price.toNat * v.maxConf.toNat / 10000 ∧
    v.minP ≤ v.quote.price ∧ v.quote.price ≤ v.maxP ∧ done = (v.quote.price == v.mark) := by
  unfold settlePlan at h
  obtain ⟨widest, hw, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, hc, h⟩ := Scalar.eval_ok_bind.mp h
  have hc := Scalar.eval_ok_require.mp hc
  obtain ⟨_, hp, h⟩ := Scalar.eval_ok_bind.mp h
  have hp := Scalar.eval_ok_require.mp hp
  have h := Scalar.eval_ok_pure.mp h
  have ew := Percolator.Oracles.Proofs.EwmaCrankPlan.mulDiv_ok hw
  have bps : BPS_DEN.toNat = 10000 := by decide
  rw [bps] at ew
  simp only [decide_eq_true_eq, Bool.and_eq_true, ge_iff_le] at hc hp
  have small := widest.toNat_lt
  refine ⟨by omega, ?_, hp.1, hp.2, h.symm⟩
  have := UInt64.le_iff_toNat_le.mp hc
  omega

def rows : OpcodeRows := [(0, Percolator.EwmaOracle.init), (1, handleCrank), (2, handleTriggerSettle)]

theorem dispatch_eq : dispatch = dispatchRows rows PErr.invalidInstruction :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

def kinds : OpcodeRows :=
  [(FEED_CUSTOM, settleCustom), (FEED_PYTH_V2, settlePyth),
   (FEED_CHAINLINK, settleChainlink),
   (FEED_SWITCHBOARD, settleSwitchboard)]

/-- A successful `[2, kind]` ran the entry of that kind. -/
theorem kind_row {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (run : handleTriggerSettle ACC_MEM_LO st = .ok () post) :
    2 ≤ ix.size ∧ ∃ h, (byteArrayRead ix 1, h) ∈ kinds ∧
      h ACC_MEM_LO st = .ok () post := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  unfold handleTriggerSettle at run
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
  have chosen : selectOp kinds Percolator.OracleAdapter.OErr.badFeedFormat (byteArrayRead ix 1)
      ACC_MEM_LO st = .ok () post := run
  exact ⟨long, (selectOp_iff (by decide)).mp chosen⟩

/-- A successful `[2, kind]` of the program ran the entry that the table names for `kind`. -/
theorem route {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} {k : UInt8} {entry : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling dispatch c ms sg ix pid c' calls) (op : byteArrayRead ix 0 = 2)
    (kind : byteArrayRead ix 1 = k) (row : (k, entry) ∈ kinds) :
    RanCalling entry c ms sg ix pid c' calls := by
  rw [dispatch_eq] at success
  obtain ⟨_, h, member, ran⟩ := RanCalling.row bounds success
  rw [op] at member
  have : h = handleTriggerSettle := by simpa [rows] using member
  subst this
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
      recorded⟩ :=
    ran
  obtain ⟨_, h', member, done⟩ := kind_row bounds same run
  rw [kind] at member
  have unique : (kinds.map Prod.fst).Nodup := by decide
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
  exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, done, rfl, recorded⟩

/-! ### The sentences -/

/-- What the checks shared by all kinds say about an accepted read. -/
theorem state_ok {x : Inputs (Fin 4)} {slot expiry : UInt64}
    (h : (settleStateQ (l := 2) slot).eval x = .ok expiry) :
    byteArrayRead (x.acct 0).data Rec.Oracle.modeOff.toNat = MODE_TERMINAL ∧
    byteArrayRead (x.acct 0).data Rec.Oracle.stateOff.toNat = STATE_LIVE ∧
    x.key 3 = (Key.field 0 Rec.Oracle.percProgOff).get x ∧
    x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x ∧
    (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
    byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.marketIdOff.toNat = cfgWord x Rec.Oracle.marketIdOff ∧
    byteArrayRead (x.acct 1).data Percolator.Rec.Market.statusOff.toNat = STATUS_ACTIVE ∧
    expiry = cfgWord x Rec.Oracle.expirySlotOff ∧ expiry ≤ slot := by
  unfold settleStateQ at h
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
  obtain ⟨h1, h2, h3, h4, hd, hm, h5, h6, rfl⟩ := h
  exact ⟨h1, h2, of_decide_eq_true h3, of_decide_eq_true h4, of_decide_eq_true hd, hm, h5, rfl, h6⟩

theorem feed_ok {x : Inputs (Fin 4)} {kind : UInt8} {age : UInt64}
    (h : (settleFeedQ (l := 2) kind).eval x = .ok age) :
    Pinned x kind ∧ age = ageLimit x kind := by
  unfold settleFeedQ at h
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
  obtain ⟨h1, h2, h3, rfl⟩ := h
  exact ⟨⟨h1, of_decide_eq_true h2, of_decide_eq_true h3⟩, rfl⟩

theorem tail_ok {x : Inputs (Fin 4)} {word0 : UInt64} {q : Quote} {v : SettleView}
    (h : (settleTailQ (l := 2) word0 q).eval x = .ok v) :
    q.fresh = true ∧ v.word0 = word0 ∧ v.quote = q ∧ v.maxConf = cfgWord x Rec.Oracle.settleMaxConfBpsOff ∧
      v.minP = cfgWord x Rec.Oracle.minSettlePriceOff ∧ v.maxP = cfgWord x Rec.Oracle.maxSettlePriceOff ∧
      v.mark = byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.markPriceOff.toNat := by
  unfold settleTailQ at h
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
  obtain ⟨h1, rfl⟩ := h
  exact ⟨h1, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What every settle read gives: the state checks, and a fresh quote from the pinned feed. -/
def Read (quoted : Inputs (Fin 4) → Quote → Prop) (slot : UInt64) (x : Inputs (Fin 4))
    (v : SettleView) : Prop :=
  ∃ expiry, (settleStateQ (l := 2) slot).eval x = .ok expiry ∧ quoted x v.quote ∧
    (settleTailQ (l := 2) (byteArrayReadU64 (x.acct 0).data 0) v.quote).eval x = .ok v

theorem settled {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall}
    {quoted : Inputs (Fin 4) → Handler.ClockNow → Quote → Prop}
    (bounds : AgaveTxBounds c ms sg ix) (bounded : (settle read c.slot).toUpdateN.Bounded)
    (means : ∀ x v, (read c.slot).eval x = .ok v →
      Read (fun x q => quoted x ⟨c.slot, c.unixTimestamp⟩ q) c.slot x v)
    (success : RanCalling (Handler.entry (settle read) getClockSlot PErr.aliasedAccounts)
      c ms sg ix pid c' calls) :
    Settled quoted c c' ms sg ix pid calls := by
  obtain ⟨count, v, done, saw, sat, inner, computed, none, wrote⟩ := settle_ran bounds bounded success
  obtain ⟨expiry, hs, hq, ht⟩ := means _ _ inner
  obtain ⟨s1, s2, s3, s4, sd, sm, s5, s6, s7⟩ := state_ok hs
  obtain ⟨fresh, w0, _, mc, mn, mx, mark⟩ := tail_ok ht
  obtain ⟨p5, p1, p2, p3, p4⟩ := plan_ok computed
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  refine ⟨_, v.quote, saw, ⟨cfg.writable rfl, cfg.owner, cfg.lamports rfl, cfg.exactSize _ rfl,
    cfg.tag _ _ rfl, s1, s2, s3, s4, ⟨sd, sm⟩, mkt.owner, mkt.lamports rfl, mkt.exactSize _ rfl, mkt.tag _ _ rfl, s5,
    s6 ▸ s7, hq,
    fresh, ?_, ?_, ?_, ?_⟩, none, ?_⟩
  · rw [← mc]; exact p5
  · rw [mc] at p1; exact p1
  · rw [mn] at p2; exact p2
  · rw [mx] at p3; exact p3
  · rw [← w0, ← mark, ← p4]
    exact wrote

theorem custom : SettleOfKind FEED_CUSTOM (FeedQuoted FEED_CUSTOM) := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine settled bounds (custom_bounded _) (fun x v h => ?_)
    (route (entry := settleCustom) bounds success op kind (List.Mem.head _))
  unfold settleCustomRead at h
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
  obtain ⟨expiry, hs, age, ha, q, hq, ht⟩ := h
  obtain ⟨pinned, rfl⟩ := feed_ok ha
  have e := (state_ok hs).2.2.2.2.2.2.2.1
  have q' := (tail_ok ht).2.2.1
  refine ⟨expiry, hs, ⟨pinned, ?_⟩, q'.symm ▸ ht⟩
  rw [e] at hq
  exact quoted (q'.symm ▸ hq)

theorem chainlink : SettleOfKind FEED_CHAINLINK (FeedQuoted FEED_CHAINLINK) := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine settled bounds (chainlink_bounded _) (fun x v h => ?_)
    (route (entry := settleChainlink) bounds success op kind (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  unfold settleChainlinkRead at h
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
  obtain ⟨expiry, hs, age, ha, q, hq, ht⟩ := h
  obtain ⟨pinned, rfl⟩ := feed_ok ha
  have e := (state_ok hs).2.2.2.2.2.2.2.1
  have q' := (tail_ok ht).2.2.1
  refine ⟨expiry, hs, ⟨pinned, ?_⟩, q'.symm ▸ ht⟩
  rw [e] at hq
  exact quoted (q'.symm ▸ hq)

theorem switchboard : SettleOfKind FEED_SWITCHBOARD (FeedQuoted FEED_SWITCHBOARD) := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine settled bounds (switchboard_bounded _) (fun x v h => ?_)
    (route (entry := settleSwitchboard) bounds success op kind (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _)))))
  unfold settleSwitchboardRead at h
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
  obtain ⟨expiry, hs, age, ha, q, hq, ht⟩ := h
  obtain ⟨pinned, rfl⟩ := feed_ok ha
  have e := (state_ok hs).2.2.2.2.2.2.2.1
  have q' := (tail_ok ht).2.2.1
  refine ⟨expiry, hs, ⟨pinned, ?_⟩, q'.symm ▸ ht⟩
  rw [e] at hq
  exact quoted (q'.symm ▸ hq)

theorem pyth : SettleOfKind FEED_PYTH_V2 PythQuoted := by
  intro c c' ms sg ix pid calls bounds success op kind
  have timed := Handler.untimed (fun now => settle (settlePythRead now.unixTime) now.slot) bounds
    (route (entry := settlePyth) bounds success op kind (List.Mem.tail _ (List.Mem.head _)))
  refine settled bounds (pyth_bounded _ _) (fun x v h => ?_) timed
  unfold settlePythRead at h
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
  obtain ⟨expiry, hs, age, ha, q, hq, _, posted, published, ht⟩ := h
  obtain ⟨pinned, rfl⟩ := feed_ok ha
  have e := (state_ok hs).2.2.2.2.2.2.2.1
  have q' := (tail_ok ht).2.2.1
  refine ⟨expiry, hs, ⟨pinned, quoted (q'.symm ▸ hq), ?_, ?_⟩, q'.symm ▸ ht⟩
  · rw [e] at posted
    exact posted
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at published
    rw [e] at published
    exact published

theorem onlyKinds : OnlyKinds := by
  intro c c' ms sg ix pid calls bounds success op
  rw [dispatch_eq] at success
  obtain ⟨_, h, member, ran⟩ := RanCalling.row bounds success
  rw [op] at member
  have : h = handleTriggerSettle := by simpa [rows] using member
  subst this
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
      recorded⟩ :=
    ran
  obtain ⟨long, _, member, _⟩ := kind_row bounds same run
  simp only [kinds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  refine ⟨long, ?_⟩
  rcases member with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr e))

end Percolator.Oracles.Proofs.EwmaSettle
