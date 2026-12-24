import Percolator.Oracles.Proofs.EwmaSettle
import LeanSVM.Verify.HandlerMeets

/-!
# Percolator.Oracles.Proofs.EwmaSettleWorks

An allowed settlement succeeds (`Handler.works_no_call`).
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaSettle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle
open LeanSVM.Verify.CheckedDispatch LeanSVM.Input HandlerContract ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler
open Percolator.Oracles.Audit.EwmaSettle
open Percolator.Oracles.Proofs.EwmaCrankProgram (quoted_eval)
open Percolator.Oracle Percolator.OracleAdapter

/-- `[2, kind]` runs the entry that the table names for `kind`. -/
theorem kind_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st post : SvmState} {h : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (long : 2 ≤ ix.size)
    (row : (byteArrayRead ix 1, h) ∈ kinds) (done : h ACC_MEM_LO st = .ok () post) :
    handleTriggerSettle ACC_MEM_LO st = .ok () post := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have short := bounds.2.2
  unfold handleTriggerSettle
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, _, valid.parseIxOnly_valid, ?_⟩
  dsimp only
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨(), st, (require_ok_iff ..).mpr ⟨?_, rfl⟩, ?_⟩
  · refine decide_eq_true ?_
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact long
  have byte : SvmState.readU8 st (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 :=
    (congrFun same _).trans (serializeTx_ix_byte c ms sg ix pid short long)
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨byteArrayRead ix 1, st, ?_, ?_⟩
  · change SvmStep.ok (SvmState.readU8 st (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)) st = _
    rw [byte]
  exact (selectOp_iff (bad := Percolator.OracleAdapter.OErr.badFeedFormat) (by decide)).mpr ⟨h, row, done⟩

theorem plan_eval {v : SettleView} (inRange : v.quote.price.toNat * v.maxConf.toNat / 10000 < 2 ^ 64)
    (narrow : v.quote.conf.toNat ≤ v.quote.price.toNat * v.maxConf.toNat / 10000)
    (low : v.minP ≤ v.quote.price) (high : v.quote.price ≤ v.maxP) :
    (settlePlan v).eval = .ok (v.quote.price == v.mark) := by
  have bps : BPS_DEN.toNat = 10000 := by decide
  have mul : (Scalar.mulDiv v.quote.price v.maxConf BPS_DEN).eval =
      .ok (UInt64.ofNat (v.quote.price.toNat * v.maxConf.toNat / 10000)) := by
    change (if BPS_DEN ≠ 0 ∧ v.quote.price.toNat * v.maxConf.toNat / BPS_DEN.toNat < 2 ^ 64 then
        Except.ok (UInt64.ofNat (v.quote.price.toNat * v.maxConf.toNat / BPS_DEN.toNat))
      else .error Err.arithmeticOverflow) = _
    rw [bps, ite_eq_left ⟨by decide, inRange⟩]
  unfold settlePlan
  refine Scalar.eval_ok_bind.mpr ⟨_, mul, ?_⟩
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · refine decide_eq_true ?_
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' inRange]
    exact narrow
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, Scalar.eval_ok_pure.mpr rfl⟩
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨low, high⟩

theorem state_eval {x : Inputs (Fin 4)} {slot : UInt64}
    (terminal : byteArrayRead (x.acct 0).data Rec.Oracle.modeOff.toNat = MODE_TERMINAL)
    (live : byteArrayRead (x.acct 0).data Rec.Oracle.stateOff.toNat = STATE_LIVE)
    (program : x.key 3 = (Key.field 0 Rec.Oracle.percProgOff).get x)
    (market : x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x)
    (same : (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
      byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.marketIdOff.toNat = cfgWord x Rec.Oracle.marketIdOff)
    (active : byteArrayRead (x.acct 1).data Percolator.Rec.Market.statusOff.toNat = STATUS_ACTIVE)
    (expired : cfgWord x Rec.Oracle.expirySlotOff ≤ slot) :
    (settleStateQ (l := 2) slot).eval x = .ok (cfgWord x Rec.Oracle.expirySlotOff) := by
  unfold settleStateQ
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
  exact ⟨terminal, live, decide_eq_true program, decide_eq_true market, decide_eq_true same.1, same.2, active,
    expired, rfl⟩

theorem feed_eval {x : Inputs (Fin 4)} {kind : UInt8} (pinned : Pinned x kind) :
    (settleFeedQ (l := 2) kind).eval x = .ok (ageLimit x kind) := by
  unfold settleFeedQ
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
  exact ⟨pinned.1, decide_eq_true pinned.2.1, decide_eq_true pinned.2.2, rfl⟩

theorem tail_eval {x : Inputs (Fin 4)} {word0 : UInt64} {q : Quote} (fresh : q.fresh = true) :
    (settleTailQ (l := 2) word0 q).eval x = .ok ⟨word0, q, cfgWord x Rec.Oracle.settleMaxConfBpsOff,
      cfgWord x Rec.Oracle.minSettlePriceOff, cfgWord x Rec.Oracle.maxSettlePriceOff,
      byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.markPriceOff.toNat⟩ := by
  unfold settleTailQ
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
  exact ⟨fresh, rfl⟩

/-- From a handler that accepts to a step of the program. -/
theorem works_of {kind : UInt8} {quoted : Inputs (Fin 4) → Handler.ClockNow → Quote → Prop}
    {entry : Ptr → SolanaM Unit} (row : (kind, entry) ∈ kinds) (read : Chain → UInt64 → Query (Fin 4) 2 SettleView)
    (bounded : ∀ c : Chain, (settle (read c) c.slot).toUpdateN.Bounded)
    (runs : ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (cpi :
        VerifyCpiHandler)
      (linked : List (List UInt8)) (returns : Handler.ReturnData), AgaveTxBounds c ms sg ix → 4 ≤ ms.length →
      ((ms.take 4).map TxAccMeta.key).Nodup →
      entry ACC_MEM_LO (Handler.start c ms sg ix pid cpi linked returns) =
        Handler.entry (settle (read c)) getClockSlot PErr.aliasedAccounts ACC_MEM_LO
          (Handler.start c ms sg ix pid cpi linked returns))
    (means : ∀ (c : Chain) (x : Inputs (Fin 4)) (q : Quote),
      Allowed quoted x ⟨c.slot, c.unixTimestamp⟩ q →
      (read c c.slot).eval x = .ok ⟨byteArrayReadU64 (x.acct 0).data 0, q,
        cfgWord x Rec.Oracle.settleMaxConfBpsOff, cfgWord x Rec.Oracle.minSettlePriceOff,
            cfgWord x Rec.Oracle.maxSettlePriceOff,
        byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.markPriceOff.toNat⟩) :
    SettleWorks kind quoted := by
  intro d at_ cpi linked returns policy unlinked c ms sg ix signed bounds op isKind long count unique allowed
  let x := trailingInputs c ms sg ix d.progId (prefixIndex 4 count) 4
  have saw : Saw x c ms sg ix d.progId := by
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := d.progId) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  obtain ⟨q, ok⟩ := allowed x saw
  have size : ∀ (n : UInt64) (len : Nat), UInt64.ofNat len = n → n ≠ 0 → n ≤ UInt64.ofNat len := by
    intro n len e _
    rw [e]
    exact UInt64.le_refl _
  have sat : ∀ p ∈ (settle (read c) c.slot).specs, p.2.Sat x p.1 := by
    intro p hp
    simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun _ => ok.writable, fun no => absurd no Bool.false_ne_true, ok.owned, fun _ => ?_,
        fun _ _ no => absurd no (by simp),
        fun off word e => ?_, fun _ => ok.funded, fun m e => ?_⟩
      · exact size _ _ ok.size (by decide)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ok.magic
      · obtain rfl := Option.some.inj e
        exact ok.size
    · refine ⟨fun no => absurd no Bool.false_ne_true, fun no => absurd no Bool.false_ne_true, ok.marketOwner,
        fun _ => ?_, fun _ _ no => absurd no (by simp),
        fun off word e => ?_, fun _ => ok.marketFunded, fun m e => ?_⟩
      · exact size _ _ ok.marketSize (by decide)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ok.marketMagic
      · obtain rfl := Option.some.inj e
        exact ok.marketSize
  have plan : (settlePlan ⟨byteArrayReadU64 (x.acct 0).data 0, q, cfgWord x Rec.Oracle.settleMaxConfBpsOff,
      cfgWord x Rec.Oracle.minSettlePriceOff, cfgWord x Rec.Oracle.maxSettlePriceOff,
      byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.markPriceOff.toNat⟩).eval =
        .ok (q.price == byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.markPriceOff.toNat) :=
    plan_eval ok.inRange ok.narrow ok.low ok.high
  obtain ⟨c', -, -, post, run, noCalls, commit⟩ := Handler.works_no_call (settle (read c))
    (safe _) (bounded c)
    { progId := d.progId, entrypoint := Handler.entry (settle (read c)) getClockSlot
        PErr.aliasedAccounts, isOffCurve := d.isOffCurve, isProgPda := d.isProgPda, userSigns := d.userSigns,
      pdaSigns := d.pdaSigns }
    (dupErr := PErr.aliasedAccounts) (ms := ms) (sg := sg) (ix := ix) (c := c) policy unlinked rfl signed
    bounds count unique long sat (fun _ hp => (nomatch hp)) (means c x q ok) plan (fun _ => rfl)
  have entry_ : entry ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = .ok () post :=
    (runs c ms sg ix d.progId cpi linked returns bounds count unique).trans run
  have short : 0 < ix.size := by omega
  have handled : handleTriggerSettle ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) =
      .ok () post := kind_run bounds rfl long (isKind ▸ row) entry_
  have whole : d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = .ok () post := by
    rw [at_, dispatch_eq]
    exact (Handler.dispatchRows_run_at (rows := rows) (handler := handleTriggerSettle)
      (st := Handler.start c ms sg ix d.progId cpi linked returns) bounds rfl short
      (by rw [op]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (by decide)).trans handled
  refine ⟨c', ?_⟩
  rw [commit, ← noCalls]
  exact .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds unlinked whole rfl

theorem customWorks : SettleWorks FEED_CUSTOM (FeedQuoted FEED_CUSTOM) := by
  refine works_of (entry := settleCustom) (List.Mem.head _) (fun _ => settleCustomRead)
    (fun c => custom_bounded c.slot) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun c x q ok => ?_)
  obtain ⟨pinned, quote⟩ := ok.feed
  unfold settleCustomRead
  refine Query.query_bind.mpr ⟨_,
    state_eval ok.terminal ok.live ok.program ok.market ok.sameMarket ok.marketActive ok.expired, ?_⟩
  refine Query.query_bind.mpr ⟨_, feed_eval pinned, ?_⟩
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨_, quoted_eval quote, ?_⟩
  exact tail_eval ok.fresh

theorem chainlinkWorks : SettleWorks FEED_CHAINLINK (FeedQuoted FEED_CHAINLINK) := by
  refine works_of (entry := settleChainlink) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (fun _ =>
      settleChainlinkRead)
    (fun c => chainlink_bounded c.slot) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun c x q ok => ?_)
  obtain ⟨pinned, quote⟩ := ok.feed
  unfold settleChainlinkRead
  refine Query.query_bind.mpr ⟨_,
    state_eval ok.terminal ok.live ok.program ok.market ok.sameMarket ok.marketActive ok.expired, ?_⟩
  refine Query.query_bind.mpr ⟨_, feed_eval pinned, ?_⟩
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨_, quoted_eval quote, ?_⟩
  exact tail_eval ok.fresh

theorem switchboardWorks : SettleWorks FEED_SWITCHBOARD (FeedQuoted FEED_SWITCHBOARD) := by
  refine works_of (entry := settleSwitchboard) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (fun _ => settleSwitchboardRead)
    (fun c => switchboard_bounded c.slot) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun c x q ok => ?_)
  obtain ⟨pinned, quote⟩ := ok.feed
  unfold settleSwitchboardRead
  refine Query.query_bind.mpr ⟨_,
    state_eval ok.terminal ok.live ok.program ok.market ok.sameMarket ok.marketActive ok.expired, ?_⟩
  refine Query.query_bind.mpr ⟨_, feed_eval pinned, ?_⟩
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨_, quoted_eval quote, ?_⟩
  exact tail_eval ok.fresh

theorem pythWorks : SettleWorks FEED_PYTH_V2 PythQuoted := by
  refine works_of (entry := settlePyth) (List.Mem.tail _ (List.Mem.head _))
    (fun c => settlePythRead c.unixTimestamp) (fun c => pyth_bounded c.unixTimestamp c.slot)
    (fun c ms sg ix pid cpi linked returns bounds count unique =>
      Handler.entryTimed_start (fun now => settle (settlePythRead now.unixTime) now.slot) PErr.aliasedAccounts
        cpi linked returns bounds count unique)
    (fun c x q ok => ?_)
  obtain ⟨pinned, quote, posted, published⟩ := ok.feed
  unfold settlePythRead
  refine Query.query_bind.mpr ⟨_,
    state_eval ok.terminal ok.live ok.program ok.market ok.sameMarket ok.marketActive ok.expired, ?_⟩
  refine Query.query_bind.mpr ⟨_, feed_eval pinned, ?_⟩
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨_, quoted_eval quote, ?_⟩
  refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr ok.fresh, ?_⟩
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr (decide_eq_true posted), ?_⟩
  refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact published), ?_⟩
  exact tail_eval ok.fresh

theorem settlePromises : SettlePromises :=
  { custom, pyth, chainlink, switchboard, onlyKinds, customWorks, pythWorks, chainlinkWorks,
    switchboardWorks }

end Percolator.Oracles.Proofs.EwmaSettle
