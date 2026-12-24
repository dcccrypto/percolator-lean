import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.TransactionHandlerCall
import Percolator.Oracles.Proofs.EwmaCrankProgram

/-!
# Percolator.Oracles.Proofs.EwmaCrankWorks

A crankable oracle can be cranked (`Handler.works_call_seeds`).
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.CheckedDispatch LeanSVM.Input LeanSVM.Verify.DslPdaQuery
open Percolator Percolator.Oracle Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.EwmaCrankProgram Percolator.Core.Audit.PriceAnswers

/-- `[1, kind]` runs the entry that the table names for `kind`. -/
theorem crank_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st post : SvmState} {h : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (long : 2 ≤ ix.size)
    (row : (byteArrayRead ix 1, h) ∈
      [(FEED_CUSTOM, crankCustom), (FEED_PYTH_V2, crankPyth),
        (FEED_CHAINLINK, crankChainlink),
        (FEED_SWITCHBOARD, crankSwitchboard), (KIND_SETTLING, crankSettling)])
    (done : h ACC_MEM_LO st = .ok () post) : handleCrank ACC_MEM_LO st = .ok () post := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have short := bounds.2.2
  unfold handleCrank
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

/-- The checks and words that all kinds read. -/
theorem view_eval {x : Inputs (Fin 5)} {st : UInt8} {quote : CrankCfg → Query (Fin 5) 2 Quote}
    {q : Quote} (inState : byteArrayRead (x.acct 0).data Rec.Oracle.stateOff.toNat = st)
    (core : x.key 4 = (Key.field 0 Rec.Oracle.percProgOff).get x)
    (named : x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x)
    (same : (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
      byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.marketIdOff.toNat =
        byteArrayReadU64 (x.acct 0).data Rec.Oracle.marketIdOff.toNat)
    (feed : (quote (cfgOf (x.acct 0).data)).eval x = .ok q) :
    (crankViewQ st quote).eval x =
      .ok ⟨byteArrayReadU64 (x.acct 0).data 0, st, cfgOf (x.acct 0).data, mktOf (x.acct 1).data, q⟩ := by
  unfold crankViewQ crankStateQ crankCfgQ crankMktQ
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
  exact ⟨⟨inState, decide_eq_true core, decide_eq_true named, decide_eq_true same.1, same.2⟩, q, feed, rfl⟩

theorem live_eval {x : Inputs (Fin 5)} {kind : UInt8} (pinned : Pinned x kind) :
    (liveFeedQ (l := 2) kind).eval x = .ok () := by
  unfold liveFeedQ
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
  exact ⟨pinned.1, decide_eq_true pinned.2.1, decide_eq_true pinned.2.2⟩

/-- From a handler that accepts to a step of the program. -/
theorem works_of {kind state : UInt8}
    {quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop}
    {entry : Ptr → SolanaM Unit}
    (moves : ∀ (x : Inputs (Fin 5)) (rest : List TrailEntry) now cfg q,
      quoted { x with rest := rest } now cfg q → quoted x now cfg q)
    (row : (kind, entry) ∈
      [(FEED_CUSTOM, crankCustom), (FEED_PYTH_V2, crankPyth),
        (FEED_CHAINLINK, crankChainlink),
        (FEED_SWITCHBOARD, crankSwitchboard), (KIND_SETTLING, crankSettling)])
    (read : Chain → UInt64 → Query (Fin 5) 2 CrankView)
    (bounded : ∀ c : Chain, (crank (read c) c.slot).toUpdateN.Bounded)
    (runs : ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
      (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (returns : Handler.ReturnData), AgaveTxBounds c ms sg ix →
      5 ≤ ms.length → ((ms.take 5).map TxAccMeta.key).Nodup →
      entry ACC_MEM_LO (Handler.start c ms sg ix pid cpi linked returns) =
        Handler.entry (crank (read c)) getClockSlot PErr.aliasedAccounts ACC_MEM_LO
          (Handler.start c ms sg ix pid cpi linked returns))
    (means : ∀ (c : Chain) (x : Inputs (Fin 5)) (q : Quote) (o : CrankOut),
      Crankable state quoted x ⟨c.slot, c.unixTimestamp⟩ q o →
      (read c c.slot).eval x =
        .ok ⟨byteArrayReadU64 (x.acct 0).data 0, state, cfgOf (x.acct 0).data, mktOf (x.acct 1).data, q⟩) :
    Works kind state quoted := by
  intro d at_ cpi linked returns policy unlinked c ms sg ix signed bounds op isKind long count unique x₀ q o saw₀ ok₀
    accepts₀
  let x := trailingInputs c ms sg ix d.progId (prefixIndex 5 count) 5
  have saw : Saw x c ms sg ix d.progId := by
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := d.progId) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys : x.key = x₀.key := funext fun i => by
    have listed := saw.keys.symm.trans saw₀.keys
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at listed
    obtain ⟨zero, one, two, three, four, -⟩ := listed
    match i with
    | 0 => exact zero
    | 1 => exact one
    | 2 => exact two
    | 3 => exact three
    | 4 => exact four
  have accts : x.acct = x₀.acct := funext fun i => by rw [saw.acct i, saw₀.acct i, keys]
  have flags : x.writable = x₀.writable := funext fun i => by rw [saw.writable i, saw₀.writable i, keys]
  have signs : x.signer = x₀.signer := funext fun i => by rw [saw.signer i, saw₀.signer i, keys]
  have data : x.ix = x₀.ix := saw.data.trans saw₀.data.symm
  have program : x.pid = x₀.pid := saw.program.trans saw₀.program.symm
  have same : x₀ = { x with rest := x₀.rest } := by
    clear_value x
    obtain ⟨key, acct, writable, signer, packet, pid, rest⟩ := x₀
    obtain ⟨key', acct', writable', signer', packet', pid', rest'⟩ := x
    dsimp only at keys accts flags signs data program
    subst keys accts flags signs data program
    rfl
  have ok : Crankable state quoted x ⟨c.slot, c.unixTimestamp⟩ q o := by
    rw [same] at ok₀
    exact ⟨ok₀.writable, ok₀.funded, ok₀.oracle, ok₀.inState, ok₀.core, ok₀.named, ok₀.sameMarket, ok₀.market,
    ok₀.held, ok₀.open_,
      ok₀.authority, moves _ _ _ _ _ ok₀.feed, ok₀.decided⟩
  have accepts : ∀ c₁, Wrote c c₁ d.progId (written x c.slot state o) →
      LeanSVM.Verify.Accepts cpi (x.key 4) (callData o) [(x.key 1, true, false), (x.key 3, false, true)] c₁ := by
    unfold written
    rw [keys, accts]
    exact accepts₀
  have same_written : written x₀ c.slot state o = written x c.slot state o := by
    unfold written
    rw [keys, accts]
  rw [← keys, same_written]
  have size : ∀ (n : UInt64) (len : Nat), len = n.toNat → n ≤ UInt64.ofNat len ∧ UInt64.ofNat len = n := by
    intro n len e
    rw [e, UInt64.ofNat_toNat]
    exact ⟨UInt64.le_refl _, rfl⟩
  have sat : ∀ p ∈ (crank (read c) c.slot).specs, p.2.Sat x p.1 := by
    intro p hp
    simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun _ => ok.writable, fun no => absurd no Bool.false_ne_true, ok.oracle.1, fun _ => ?_,
        fun _ _ no => absurd no (by simp), fun off word e => ?_, fun _ => ok.funded, fun m e => ?_⟩
      · exact (size _ _ ok.oracle.2.1).1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ok.oracle.2.2
      · obtain rfl := Option.some.inj e
        exact (size _ _ ok.oracle.2.1).2
    · refine ⟨fun no => absurd no Bool.false_ne_true, fun no => absurd no Bool.false_ne_true, ok.market.1,
        fun _ => ?_, fun _ _ no => absurd no (by simp), fun off word e => ?_, fun _ => ok.held, fun m e => ?_⟩
      · exact (size _ _ ok.market.2.1).1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ok.market.2.2
      · obtain rfl := Option.some.inj e
        exact (size _ _ ok.market.2.1).2
  have readRun := means c x q o ok
  have address : pdaMatchesBytes (keySeeds TAG_EWMA_AUTH (x.key 0) (cfgOf (x.acct 0).data).bump) d.progId
      (x.key 3) = true := by
    have found := tryFindPda_some_spec _ _ ok.authority
    rw [show x.pid = d.progId from saw.program] at found
    obtain ⟨-, -, digest, -, offCurve, -⟩ := found
    change pdaMatchesBytes (keySeeds TAG_EWMA_AUTH (x.key 0)
        (byteArrayRead (x.acct 0).data Rec.Oracle.pdaBumpOff.toNat))
      d.progId (x.key 3) = true
    rw [pdaMatchesBytes_eq_true_iff]
    refine ⟨?_, offCurve⟩
    rw [digest]
    simp [keySeeds, flattenSeedBytes, Percolator.Oracles.Audit.EwmaInit.seeds]
  have different : x.key 1 ≠ x.key 3 := fun equal => by
    have listed := saw.keys
    rw [listed] at unique
    simp only [List.ofFn_succ, List.ofFn_zero] at unique
    have later := (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1
    exact later (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl equal)))
  have entries : ∀ v : CrankView, (updateOracleCall.entries v c.slot o).list = [(1, true, false), (3, false, true)] :=
    fun _ => rfl
  obtain ⟨calls, c', -, called, kept, post, ran, sameCalls, commit⟩ := Handler.works_call_seeds
    (crank (read c)) (safe (read c) _) (bounded c) (spec := updateOracleCall)
    (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) (signs := [x.key 3])
    { progId := d.progId, entrypoint := Handler.entry (crank (read c)) getClockSlot PErr.aliasedAccounts,
      isOffCurve := d.isOffCurve, isProgPda := d.isProgPda, userSigns := d.userSigns, pdaSigns := d.pdaSigns }
    (dupErr := PErr.aliasedAccounts) (ms := ms) (sg := sg) (ix := ix) (c := c) policy unlinked rfl signed
    bounds count unique long sat (fun _ hp => (nomatch hp)) readRun ok.decided
    (fun _ => ⟨0, x.key 3, rfl, rfl, rfl, address⟩)
    (fun _ =>
      { program := ok.core
        different := by
          rw [entries]
          exact List.nodup_cons.mpr ⟨fun h => different (List.mem_singleton.mp h),
            List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
        writable := fun e member writes => by
          rw [entries] at member
          rcases List.mem_cons.mp member with rfl | member
          · exact ok.open_
          rw [List.mem_singleton.mp member] at writes
          exact nomatch writes
        signed := fun e member signing => by
          rw [entries] at member
          rcases List.mem_cons.mp member with rfl | member
          · exact nomatch signing
          rw [List.mem_singleton.mp member]
          exact List.mem_append_left _ (List.mem_singleton.mpr rfl) })
    (fun _ c₁ wrote => by
      rw [show updateOracleCall.target.eval x = x.key 4 from ok.core.symm]
      exact accepts c₁ wrote)
    (by
      change Query.Fits x 0 Rec.Oracle.percProgOff 32
      unfold Query.Fits
      rw [ok.oracle.2.1]
      decide)
  obtain ⟨made, one, is⟩ := called
  have short : 0 < ix.size := by omega
  have entry_ : entry ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = .ok () post :=
    (runs c ms sg ix d.progId cpi linked returns bounds count unique).trans ran
  have handled : handleCrank ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = .ok () post :=
    crank_run bounds rfl long (isKind ▸ row) entry_
  have whole : d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = .ok () post := by
    rw [at_, dispatch_eq]
    exact (Handler.dispatchRows_run_at (rows := rows) (handler := handleCrank)
      (st := Handler.start c ms sg ix d.progId cpi linked returns) bounds rfl short
      (by rw [op]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)).trans handled
  refine ⟨c', made, ?_, is, kept⟩
  rw [commit, ← one, ← sameCalls]
  exact .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds unlinked whole rfl

theorem customWorks : Works FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM) := by
  refine works_of (entry := crankCustom) (fun _ _ _ _ _ h => h) (List.Mem.head _) (fun _ => customRead)
    (fun c => custom_bounded c.slot) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun c x q o ok => ?_)
  obtain ⟨pinned, quote⟩ := ok.feed
  refine view_eval ok.inState ok.core ok.named ok.sameMarket ?_
  exact Query.query_bind.mpr ⟨(), live_eval pinned, quoted_eval quote⟩

theorem chainlinkWorks : Works FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK) := by
  refine works_of (entry := crankChainlink) (fun _ _ _ _ _ h => h) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    (fun _ => chainlinkRead) (fun c => chainlink_bounded c.slot) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun c x q o ok => ?_)
  obtain ⟨pinned, quote⟩ := ok.feed
  refine view_eval ok.inState ok.core ok.named ok.sameMarket ?_
  exact Query.query_bind.mpr ⟨(), live_eval pinned, quoted_eval quote⟩

theorem switchboardWorks : Works FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD) := by
  refine works_of (entry := crankSwitchboard) (fun _ _ _ _ _ h => h)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    (fun _ => switchboardRead) (fun c => switchboard_bounded c.slot) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun c x q o ok => ?_)
  obtain ⟨pinned, quote⟩ := ok.feed
  refine view_eval ok.inState ok.core ok.named ok.sameMarket ?_
  exact Query.query_bind.mpr ⟨(), live_eval pinned, quoted_eval quote⟩

theorem pythWorks : Works FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2) := by
  refine works_of (entry := crankPyth) (fun _ _ _ _ _ h => h) (List.Mem.tail _ (List.Mem.head _))
    (fun c => pythRead c.unixTimestamp) (fun c => pyth_bounded c.unixTimestamp c.slot)
    (fun c ms sg ix pid cpi linked returns bounds count unique =>
      Handler.entryTimed_start (fun now => crank (pythRead now.unixTime) now.slot) PErr.aliasedAccounts
        cpi linked returns bounds count unique)
    (fun c x q o ok => ?_)
  obtain ⟨pinned, quote⟩ := ok.feed
  refine view_eval ok.inState ok.core ok.named ok.sameMarket ?_
  refine Query.query_bind.mpr ⟨(), live_eval pinned, ?_⟩
  exact Query.query_bind.mpr ⟨_, rfl, quoted_eval quote⟩

theorem settlingWorks : Works KIND_SETTLING STATE_SETTLING NoQuote := by
  refine works_of (entry := crankSettling) (fun _ _ _ _ _ h => h)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    (fun _ => settlingRead) (fun c => settling_bounded c.slot) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun c x q o ok => ?_)
  refine view_eval ok.inState ok.core ok.named ok.sameMarket ?_
  rw [show q = ⟨false, 0, 0⟩ from ok.feed]
  rfl

theorem everyKindWorks : EveryKindWorks :=
  ⟨customWorks, pythWorks, chainlinkWorks, switchboardWorks, settlingWorks⟩

end Percolator.Oracles.Proofs.EwmaCrankProgram
