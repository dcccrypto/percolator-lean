import Percolator.Oracles.Audit.EwmaPriceFromTheOracle
import Percolator.Oracles.Proofs.EwmaHistory
import Percolator.Oracles.Proofs.PriceFromTheFeed

/-! # A market with the EWMA oracle

Proofs of `Oracles/Audit/EwmaPriceFromTheOracle.lean`. What Core's instructions can do to a price is taken from
`PriceFromTheFeed` (`core_runs_price`). -/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaPriceFromTheOracle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator Percolator.EwmaOracle Percolator.Oracles.Audit
open Percolator.Core.Audit Percolator.Oracles.Audit.EwmaOracle Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Audit.EwmaInit (Init)
open Percolator.Oracles.Audit.EwmaPriceFromTheOracle
open Percolator.BufferPools.Audit.ShareValue (Step AnyStep CoreRun CoreRuns)
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Proofs.EwmaHandler Percolator.Oracles.Proofs.EwmaCrankHandler
open Percolator.Oracles.Proofs.AdapterHistory (reaped)
open Percolator.Oracles.Proofs.PriceFromTheFeed (core_runs_price core_view)

/-! ### The price decision -/

private theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  change (if a ≤ b then a else b).toNat = _
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

private theorem toNat_max (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  change (if a ≤ b then b else a).toNat = _
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

/-- A good crank: the mark goes towards the feed, and the last good price as far as it must to lie between them. -/
private theorem near_band (b old price mark next : Nat)
    (was : mark ≤ old + old * b / 10000 ∧ old ≤ mark + old * b / 10000)
    (toward : (mark ≤ price ∧ mark ≤ next ∧ next ≤ price) ∨ (price ≤ mark ∧ price ≤ next ∧ next ≤ mark) ∨
      next = price) :
    let last := max (min next price) (min old (max next price))
    next ≤ last + last * b / 10000 ∧ last ≤ next + last * b / 10000 := by
  intro last
  have mono (x y : Nat) (h : x ≤ y) : x * b / 10000 ≤ y * b / 10000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right b h)
  by_cases below : old < min next price
  · have is : last = min next price := by omega
    by_cases up : next ≤ price
    · have : last = next := by omega
      omega
    · have p : last = price := by omega
      have := mono old price (by omega)
      rw [p]
      omega
  by_cases above : max next price < old
  · have is : last = max next price := by omega
    by_cases down : price ≤ next
    · have : last = next := by omega
      omega
    · have p : last = price := by omega
      rw [p]
      by_cases small : b ≤ 10000
      · have step : old * b / 10000 ≤ price * b / 10000 + (old - price) := by
          have split : old * b = price * b + (old - price) * b := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          have le : old * b ≤ price * b + (old - price) * 10000 := by
            rw [split]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _
          have := Nat.div_le_div_right (c := 10000) le
          rwa [Nat.add_mul_div_right _ _ (by decide : 0 < 10000)] at this
        omega
      · have wide : price ≤ price * b / 10000 :=
          (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_le_mul_left _ (by omega))
        omega
  · have is : last = old := by omega
    rw [is]
    omega

/-- A crank keeps the mark within the band, and stores a slot from which its own is at most `maxDrift` on. -/
theorem crank_keeps {x : Facts} {o : CrankOut} (decided : x.decides = .ok o)
    (was : InBand x.mkt.mark x.cfg.lastLive x.cfg.band) :
    InBand o.mark o.lastLive x.cfg.band ∧ x.slot.toNat ≤ o.liveSlot.toNat + x.cfg.maxDrift.toNat := by
  obtain ⟨takes, gives⟩ := Percolator.Oracles.Proofs.EwmaCrankReal.promises.1 x o decided
  unfold InBand at was ⊢
  by_cases good : x.Good
  · obtain ⟨goes, near, live⟩ := gives.1 good
    refine ⟨?_, by rw [live]; omega⟩
    rw [near]
    unfold Facts.nearest
    rw [toNat_max, toNat_min, toNat_min, toNat_max]
    refine near_band _ _ _ x.mkt.mark.toNat _ was ?_
    unfold Facts.GoesTo at goes
    dsimp only at goes
    cases empty : x.mkt.empty <;> rw [empty] at goes
    · simp only [Bool.false_eq_true, ite_false] at goes
      split at goes <;> omega
    · simp only [ite_true] at goes
      exact .inr (.inr goes)
  · obtain ⟨mark, last, live⟩ := gives.2 good
    have recent : x.Recent := by
      rcases takes.2.2.2.2.2.1 with is | ⟨_, _, recent, _⟩
      · exact absurd is good
      · exact recent
    constructor
    · rw [mark, last]
      unfold Facts.drift
      dsimp only
      split
      · exact was
      split <;> omega
    · rw [live]
      unfold Facts.Recent at recent
      rw [UInt64.le_iff_toNat_le] at recent
      by_cases h : x.cfg.liveSlot ≤ x.slot
      · rw [UInt64.toNat_sub_of_le _ _ h] at recent
        omega
      · rw [UInt64.le_iff_toNat_le] at h
        omega

/-! ### The crank's call ran Core -/

/-- A successful crank called the Core that it names, and the market got the decided mark at this slot. -/
theorem crank_sets (d : Crank) (ok : d.ok) (deployed : Deployed d.core.key Percolator.Core.program d.cpi d.linked)
    (small : (d.c.acctOrEmpty d.market.key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    ∃ o, d.Decides o ∧ (marketAt d.committed d.market.key).markPrice = o.mark ∧
      (marketAt d.committed d.market.key).lastOracleSlot = d.c.slot := by
  obtain ⟨_, may, _⟩ : ∃ made : CpiCall, d.Allowed ∧ True := by
    obtain ⟨_, made, _, may, _⟩ := EwmaCrankPromises.did d ok
    exact ⟨made, may, trivial⟩
  obtain ⟨_, less, unique, _, _, _, same, _⟩ := may
  obtain ⟨apartMarket, _, _⟩ := EwmaCrankPromises.core_apart unique
  -- the run of the handler of this kind, with its linked programs
  obtain ⟨post, run, accepted⟩ := ok
  have ok : d.ok := ⟨post, run, accepted⟩
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  rw [d.at_start routedCrank, EwmaCrankPromises.crank_run (pid := d.pid) (st := d.start) d.fits rfl] at run
  split at run
  rotate_left
  · exact nomatch run
  obtain ⟨entry, member, run⟩ := (CheckedDispatch.selectOp_iff (by decide)).mp run
  have linkedRun : RanLinked d.linked d.cpi entry d.c d.metas d.sg d.ix d.pid d.committed d.calls :=
    ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, run,
      committed, calls.symm⟩
  have plain : RanLinked d.linked d.cpi (Handler.entry (handler d.kind d.c.unixTimestamp) getClockSlot
      PErr.aliasedAccounts) d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    rcases (kinds_are _ member).2 with rfl | ⟨g, is, rfl⟩
    · exact Handler.untimed_linked (fun now => handler d.kind now.unixTime now.slot) d.fits linkedRun
    · change RanLinked d.linked d.cpi (Handler.entry (handler (byteArrayRead d.ix 1) d.c.unixTimestamp) getClockSlot
        PErr.aliasedAccounts) d.c d.metas d.sg d.ix d.pid d.committed d.calls
      rw [is]
      exact linkedRun
  -- what it read and decided
  obtain ⟨_, v, o, _, sat, read, computed, _⟩ :=
    Handler.ran_call (handler d.kind d.c.unixTimestamp) (safe _ _) (bounded _ _ _) (spec := updateOracleCall)
      (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) d.fits (ran_kind d ok).2.2
  obtain ⟨_, q, reads, rfl⟩ := (read_iff d less).mp read
  have decides : d.Decides o := ⟨q, reads, computed⟩
  have program : (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 d.enough) 5).key
      updateOracleCall.progSlot = d.core.key := rfl
  have all := Handler.accepted_all (handler d.kind d.c.unixTimestamp) (safe _ _) (bounded _ _ _)
    (spec := updateOracleCall) sized (when_ := fun _ _ _ => true)
    (fun a slot new p => EwmaOracle.crank_after (readOf d.kind d.c.unixTimestamp) d.c.slot a slot new p)
    rfl d.fits plain d.enough read computed rfl (by rw [program]; exact deployed.1)
  dsimp only at all
  rw [program] at all
  have all : AcceptedAll d.cpi d.core.key (request o) d.asked d.pid
      (List.ofFn fun _ : Fin 1 => (d.oracle.key, EwmaCrankPromises.words o)) d.c d.committed := all
  obtain ⟨c₁, c₀, after, wrote, held, clock, called, holds⟩ := all.ran deployed
  have untouched : c₁.acctOrEmpty d.market.key = d.c.acctOrEmpty d.market.key :=
    wrote.others _ (by
      intro h
      simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.mem_singleton] at h
      exact apartMarket h)
  -- what Core did with it
  obtain ⟨inner, linked, returns, signers, ix, post', policy, unlinked, data, -, bounds, run', accepted', rfl⟩ :=
    called
  obtain ⟨priceIs, long, byte⟩ := BufferPools.Proofs.WithdrawArrives.askedIs data
  let p : Core.Audit.Cranks.Price :=
    ⟨c₀, d.core.key, signers, ix, metasOf d.asked, inner, linked, returns, (by decide : 2 ≤ 2), bounds,
      ⟨long, byte⟩, policy, unlinked⟩
  have entry' : Percolator.Core.program ACC_MEM_LO p.start = .ok () post' := run'
  have okCore : p.ok := ⟨post', entry', accepted'⟩
  have done : p.committed = commitIx c₀ (metasOf d.asked) signers post' := by
    unfold Attempt.committed
    rw [p.result_of_run entry' accepted']
  obtain ⟨_, -, now, effect, ⟨live, only, size⟩, -⟩ := Core.Audit.Cranks.price_written p okCore
  have stays : (p.after.acctOrEmpty d.market.key).lamports ≠ 0 := fun none =>
    live ((congrArg (·.lamports) only).symm.trans none)
  have new : p.mkt.new = p.committed.acctOrEmpty d.market.key := p.after_survivor okCore stays
  rw [new, done] at size
  have readCore : marketAt (commitIx c₀ (metasOf d.asked) signers post') d.market.key = p.mkt.after := by
    rw [← done]
    change _ = Percolator.Rec.Market.readBytes p.mkt.new.data
    rw [new]
    rfl
  have listed : (d.market.key, true, false) ∈ d.asked := List.mem_cons_self
  have start := held _ listed
  have same0 : (c₀.acctOrEmpty d.market.key).data = (d.c.acctOrEmpty d.market.key).data := by
    have := congrArg (fun s => s.data) start
    rw [untouched] at this
    simp only [CpiAccountSnapshot.of] at this
    exact ByteArray.ext (Array.toList_inj.mp this)
  have end_ := holds d.market.key false listed
    (by rw [untouched]; exact size.trans (congrArg ByteArray.size same0)) (by rw [untouched]; exact small)
  have final : marketAt d.committed d.market.key = p.mkt.after := by
    rw [← readCore]
    unfold marketAt
    have := congrArg (fun s => s.data) end_
    simp only [CpiAccountSnapshot.of] at this
    rw [show (d.committed.acctOrEmpty d.market.key).data = _ from ByteArray.ext (Array.toList_inj.mp this)]
  refine ⟨o, decides, ?_, ?_⟩
  · rw [final, effect]
    exact priceIs
  · rw [final, now]
    exact congrArg Chain.slot (show { d.c with } = d.c from rfl) ▸ congrArg (·.clock.slot) clock

/-! ### The oracle stays unless it is cranked -/

/-- A crank of another oracle leaves this one as it is. -/
private theorem other_oracle {pid k : Pubkey} {c : Chain} (d : Crank) (ok : d.ok) (start : d.c = c)
    (here : IsOracle c pid k) (ne : d.oracle.key ≠ k) : d.committed.acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨only, _, _⟩ := EwmaCrankPromises.nothingElse d ok
  rw [← start]
  refine only k fun listed => ?_
  rcases List.mem_cons.mp listed with is | listed
  · exact ne is.symm
  have marker := ((EwmaCrankPromises.whoCan.2 d).1 ok).1.2.2.2.2.2.1.2.2.2
  have mine := here.2.2.2
  rw [← start, List.mem_singleton.mp listed] at mine
  exact absurd (marker.symm.trans mine) (by decide)

private theorem init_oracle {pid k : Pubkey} {c : Chain} (d : Init) (ok : d.ok) (start : d.c = c)
    (here : IsOracle c pid k) : d.committed.acctOrEmpty k = c.acctOrEmpty k := by
  rw [← start]
  refine (EwmaInit.effect d ok).2.2.2.1 k fun listed => ?_
  have marker := (EwmaInit.onlyIf d ok).fresh.2.2.2
  have mine := here.2.2.2
  rw [← start, List.mem_singleton.mp listed] at mine
  exact absurd (marker.symm.trans mine) (by decide)

/-- Over entries none of which calls its Core, the oracle holds the same. -/
private theorem unchanged {ewo : Deployment} (program : ewo.entrypoint = EwmaOracle.dispatch) {c c' : Chain}
    {history : List TxEntry} {k P : Pubkey} (run : HistoryPath (EntryStep ewo) c history c') :
    IsOracle c ewo.progId k → (oracleAt c k).percProg = P →
    (∀ metas sg data calls, .ours metas sg data calls ∈ history → ∀ call ∈ calls, ¬ call.programIs P) →
    oracleAt c' k = oracleAt c k := by
  induction run with
  | nil _ => exact fun _ _ _ => rfl
  | @entry a b z e es step rest ih =>
    intro here names quiet
    have next := (Percolator.Oracles.Proofs.EwmaHistory.one_entry program step here).1
    have same : oracleAt b k = oracleAt a k := by
      cases e with
      | ours ms sg ix calls =>
        rcases Percolator.Oracles.Proofs.EwmaHistory.everyCallIsDescribed ewo a b ms sg ix calls program step with
          ⟨d, ok, pid, start, stop, _⟩ | ⟨d, ok, pid, start, stop, entry⟩
        · unfold oracleAt
          rw [← stop, init_oracle d ok start here]
        · by_cases target : d.oracle.key = k
          · obtain ⟨_, made, _, may, _, one, is, _⟩ := EwmaCrankPromises.did d ok
            obtain ⟨_, _, _, _, _, _, same, _⟩ := may
            have before : d.oracle.before = oracleAt a k := by
              rw [← start, ← target]
              rfl
            rw [before] at same
            have core : d.core.key = P := (congrArg (·.1) same).symm.trans names
            have member : made ∈ calls := by
              rw [(TxEntry.ours.inj entry).2.2.2, one]
              exact List.mem_singleton_self _
            exact absurd (core ▸ is.1) (quiet ms sg ix calls List.mem_cons_self made member)
          · unfold oracleAt
            rw [← stop, other_oracle d ok start here target]
      | other p =>
        cases step with
        | other notOurs rules _ =>
          obtain ⟨live, own, size, marker⟩ := here
          cases get : a.accts k with
          | none =>
            unfold Chain.acctOrEmpty at live
            rw [get] at live
            exact absurd rfl live
          | some acct =>
            have old : a.acctOrEmpty k = acct := by
              unfold Chain.acctOrEmpty
              rw [get]
            rw [old] at own
            obtain ⟨lam, _, get'⟩ := rules.ownerRule k acct get (by
              rw [own]
              exact fun h => notOurs h.symm)
            have now : b.acctOrEmpty k = { acct with lamports := lam } := by
              unfold Chain.acctOrEmpty
              rw [get']
            unfold oracleAt
            rw [now, old]
    have done := ih next (by rw [same]; exact names)
      (fun ms sg ix calls h => quiet ms sg ix calls (List.mem_cons_of_mem _ h))
    exact done.trans same
  | reap _ ih =>
    intro here names quiet
    have same := reaped here.1
    unfold IsOracle at here
    unfold IsOracle oracleAt at ih
    unfold oracleAt at names ⊢
    rw [same] at ih
    exact ih here names quiet
  | @time a m _ _ _ accts _ ih =>
    intro here names quiet
    have same : m.acctOrEmpty k = a.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [accts]
    unfold IsOracle at here
    unfold IsOracle oracleAt at ih
    unfold oracleAt at names ⊢
    rw [same] at ih
    exact ih here names quiet

/-! ### One step -/

theorem thePriceIsTheOracles : ThePriceIsTheOracles := by
  intro ewo core c c' dex mkt k e runs fed step is same
  have program : ewo.entrypoint = EwmaOracle.dispatch := fed.programs.1.1
  have coreProgram : core.entrypoint = Percolator.Core.program := fed.programs.2.1.1
  obtain ⟨-, -, price⟩ := core_runs_price fed.programs.2.1 (core_view step) fed.market is same
  intro m m'
  cases step with
  | core run unsigned forUs once =>
    refine .inl ?_
    rcases price with p | ⟨_, r, member, signer⟩
    · exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, unchanged program forUs fed.oracle fed.names.1 once⟩
    · simp only [List.mem_singleton] at member
      subst member
      exact absurd fed.alone.2.1 (unsigned _ signer)
  | third forUs _ =>
    refine .inl ?_
    rcases price with p | ⟨_, r, member, _⟩
    · exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, unchanged program (.entry forUs (.nil _)) fed.oracle fed.names.1
        (fun _ _ _ _ h => by simp at h)⟩
    · exact absurd member List.not_mem_nil
  | @crossMarginBuffer _ _ metas sg data calls _ run forCore signed =>
    rcases Percolator.Oracles.Proofs.EwmaHistory.everyCallIsDescribed ewo c c' metas sg data calls program
      run.step with ⟨d, ok, _, start, stop, entry⟩ | ⟨d₀, ok₀, _, _, _, entry₀⟩
    · refine .inl ?_
      have none_ : calls = [] := (TxEntry.ours.inj entry).2.2.2.trans (EwmaInit.effect d ok).2.2.2.2
      rcases price with p | ⟨_, r, member, signer⟩
      · refine ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, ?_⟩
        unfold oracleAt
        rw [← stop, init_oracle d ok start fed.oracle]
      · obtain ⟨call, inside, _⟩ := signed r member _ signer fed.alone.2.1
        rw [none_] at inside
        exact absurd inside List.not_mem_nil
    -- a crank: the same instruction as an attempt that keeps the deployed `cpi`
    have sameMetas : metas = d₀.metas := (TxEntry.ours.inj entry₀).1
    have sameData : data = d₀.ix := (TxEntry.ours.inj entry₀).2.2.1
    have enough : 5 ≤ metas.length := sameMetas ▸ d₀.enough
    have opcode : 0 < data.size ∧ byteArrayRead data 0 = 1 := sameData ▸ d₀.opcode
    obtain ⟨cpi, linked, returns, post,
        deployed, policy, signedOk, bounds, unlinked, done, recorded, after, accepted⟩ := run
    let d : Crank :=
      { c := c, pid := ewo.progId, sg := sg, ix := data, metas := metas, cpi := cpi, linked := linked,
        returns := returns, enough := enough, fits := bounds, opcode := opcode, policy := policy,
        unlinked := unlinked }
    have entryRun : EwmaOracle.dispatch ACC_MEM_LO d.start = .ok () post :=
      (congrFun (congrFun program ACC_MEM_LO) d.start).symm.trans done
    have ok : d.ok := ⟨post, entryRun, accepted⟩
    have committed : d.committed = c' := by
      unfold Attempt.committed
      rw [d.result_of_run entryRun accepted]
      exact after.symm
    have made_ : d.calls = calls := by
      unfold Attempt.calls
      rw [d.result_of_run entryRun accepted]
      exact recorded
    have ran : EwmaOracle.Ran d ewo c (.ours metas sg data calls) c' :=
      ⟨ok, rfl, rfl, committed, by rw [made_]⟩
    obtain ⟨_, made, _, may, signs, one, is_, _⟩ := EwmaCrankPromises.did d ok
    rw [made_] at one
    by_cases target : d.oracle.key = k
    · refine .inr ?_
      have before : d.oracle.before = oracleAt c k := by
        rw [← target]
        rfl
      obtain ⟨_, _, _, _, _, _, named, _⟩ := may
      rw [before] at named
      have isCore : d.core.key = core.progId := (congrArg (·.1) named).symm.trans fed.names.1
      have isM : d.market.key = mkt := (congrArg (·.2.1) named).symm.trans fed.names.2.1
      have deployedCore : Deployed d.core.key Percolator.Core.program d.cpi d.linked := by
        rw [isCore, ← coreProgram]
        exact deployed
      have small : (d.c.acctOrEmpty d.market.key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
        change (c.acctOrEmpty d.market.key).data.size ≤ _
        rw [isM, fed.market.2.1]
        decide
      obtain ⟨o, decides, mark, slot⟩ := crank_sets d ok deployedCore small
      rw [committed, isM] at mark slot
      refine ⟨d, o, ran, target, isM, decides, mark, slot, ?_⟩
      obtain ⟨o', _, decides', _, _, after'⟩ := EwmaCrankPromises.asksCoreForThePrice d ok
      obtain rfl := Percolator.Oracles.Proofs.EwmaCrankReal.decides_one decides decides'
      obtain ⟨_, _, record⟩ := EwmaCrankPromises.nothingElse d ok
      have left : c'.acctOrEmpty k = d.oracle.new := by
        rw [← committed, ← target]
        exact (d.after_survivor ok record.1).symm
      dsimp only at after'
      rw [before] at after'
      refine Eq.trans ?_ after'
      unfold oracleAt
      rw [left]
      rfl
    · refine .inl ?_
      have oracleSame : oracleAt c' k = oracleAt c k := by
        unfold oracleAt
        rw [← committed, other_oracle d ok rfl fed.oracle target]
      rcases price with p | ⟨_, r, member, signer⟩
      · exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, oracleSame⟩
      -- whoever signs with the market's key is the crank of this oracle
      obtain ⟨call, inside, writable, signs_⟩ := signed r member _ signer fed.alone.2.1
      rw [one, List.mem_singleton] at inside
      subst inside
      unfold CpiCall.hasAccount at signs_
      rw [is_.2.1] at signs_
      obtain ⟨x, listed, sameKey⟩ := List.mem_map.mp signs_
      have authority : d.authority.key = (marketAt c mkt).oracleAuth := by
        simp only [EwmaCrank.Crank.asked, List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl
        · exact absurd (congrArg (·.2.2) sameKey) Bool.false_ne_true
        · exact pubkeyToBytes_injective (congrArg Prod.fst sameKey)
      have unsigned : (marketAt c mkt).oracleAuth ∉ sg := by
        intro h
        rcases signedOk _ h with ⟨-, onCurve⟩ | ⟨pda, -⟩
        · exact onCurve fed.alone.1
        · exact fed.alone.2.2.1 pda
      have itself : d.SignsAsItself := signs.resolve_right fun h => by
        have h' : d.authority.key ∈ sg := h
        rw [authority] at h'
        exact unsigned h'
      refine absurd (fed.own d.oracle.key d.oracle.before.pdaBump ?_) target
      rw [← authority]
      exact itself

/-! ### Every history -/

/-- A market that is there at the end with its old number was there at the start. -/
private theorem was_there {core : Deployment} {c c' : Chain} {es : List TxEntry} {dex mkt : Pubkey} {n : UInt64}
    (reached : Reached Percolator.Core.program core c) (path : HistoryPath (EntryStep core) c es c')
    (live : Core.Proofs.Never.LiveDex c core.progId dex) (below : n < (dexAt c dex).nextMarketId) :
    Core.Proofs.Never.LiveDex c' core.progId dex ∧ n < (dexAt c' dex).nextMarketId ∧
      (MarketOf c' core.progId dex mkt → (marketAt c' mkt).marketId = n →
        MarketOf c core.progId dex mkt ∧ (marketAt c mkt).marketId = n) := by
  have end_ := Core.Proofs.Never.along Core.Proofs.Never.opsStep
    (Inv := fun x => Core.Proofs.Never.LiveDex x core.progId dex ∧ n < (dexAt x dex).nextMarketId ∧
      (MarketOf x core.progId dex mkt → (marketAt x mkt).marketId = n →
        MarketOf c core.progId dex mkt ∧ (marketAt c mkt).marketId = n))
    path reached (Core.Proofs.Never.reached_numbered Core.Proofs.Never.opsStep reached)
    ⟨live, below, fun is same => ⟨is, same⟩⟩ (by
      intro a b _ _ step _ ⟨live, below, market⟩
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is same => ?_⟩
      rcases step.markets dex mkt is with ⟨was, rules⟩ | ⟨_, fresh, _⟩
      · exact market was ((Core.Proofs.Never.counters_number rules).symm.trans same)
      · have later := UInt64.lt_of_lt_of_le below fresh
        rw [same] at later
        exact absurd later (UInt64.lt_irrefl _))
  exact end_.2

theorem staysInBandAndInTime : StaysInBandAndInTime := by
  intro ewo core c c' dex mkt k history fed kept path
  have program : ewo.entrypoint = EwmaOracle.dispatch := fed.programs.1.1
  have numbered := Core.Proofs.Never.reached_numbered Core.Proofs.Never.opsStep fed.programs.2.1
  obtain ⟨live, below, -⟩ := numbered.markets dex mkt fed.market
  -- what holds at `x`, whether or not the market is still there
  suffices H : ∀ (a z : Chain) (es : List TxEntry), HistoryPath (AnyStep ewo core) a es z →
      ∀ (n : UInt64), Core.Proofs.Never.LiveDex a core.progId dex → n < (dexAt a dex).nextMarketId →
      Reached EwmaOracle.dispatch ewo a → Reached Percolator.Core.program core a → IsOracle a ewo.progId k →
      (MarketOf a core.progId dex mkt → (marketAt a mkt).marketId = n → Fed ewo core a dex mkt k ∧ Kept a mkt k) →
      MarketOf z core.progId dex mkt → (marketAt z mkt).marketId = n → Fed ewo core z dex mkt k ∧ Kept z mkt k by
    exact fun is same => H c c' history path _ live below fed.programs.1 fed.programs.2.1 fed.oracle
      (fun _ _ => ⟨fed, kept⟩) is same
  intro a z es run n
  induction run with
  | nil _ => exact fun _ _ _ _ _ inv is same => inv is same
  | @entry a b z e es step rest ih =>
    intro live below reachedEwo reachedCore here inv
    obtain ⟨runs, step⟩ := step
    obtain ⟨corePath, coreRun⟩ : ∃ seen, HistoryPath (EntryStep core) a seen b :=
      have h : ∀ {x y : Chain} {rs : List CoreRun}, CoreRuns core x rs y →
          ∃ seen, HistoryPath (EntryStep core) x seen y := by
        intro x y rs p
        induction p with
        | nil => exact ⟨[], .nil _⟩
        | core run _ ih => exact ih.elim fun es rest => ⟨_, .entry run rest⟩
        | other run _ ih => exact ih.elim fun es rest => ⟨_, .entry run rest⟩
      h (core_view step)
    obtain ⟨liveB, belowB, there⟩ := was_there (mkt := mkt) reachedCore coreRun live below
    obtain ⟨ewoPath, ewoRun⟩ : ∃ seen, HistoryPath (EntryStep ewo) a seen b := by
      cases step with
      | crossMarginBuffer run _ _ => exact ⟨_, .entry run.step (.nil _)⟩
      | core _ _ forUs _ => exact ⟨_, forUs⟩
      | third forUs _ => exact ⟨_, .entry forUs (.nil _)⟩
    have reachedEwoB : Reached EwmaOracle.dispatch ewo b := by
      obtain ⟨p, notSystem, c₀, before, fresh, path⟩ := reachedEwo
      exact ⟨p, notSystem, c₀, _, fresh, Core.Proofs.Never.path_append path ewoRun⟩
    have reachedCoreB : Reached Percolator.Core.program core b :=
      BufferPools.Proofs.ShareCore.reached_then reachedCore coreRun
    have hereB := (Percolator.Oracles.Proofs.EwmaHistory.kept program ewoRun here).1
    refine ih liveB belowB reachedEwoB reachedCoreB hereB fun is same => ?_
    obtain ⟨was, wasSame⟩ := there is same
    obtain ⟨fed, kept⟩ := inv was wasSame
    have same' : (marketAt b mkt).marketId = (marketAt a mkt).marketId := same.trans wasSame.symm
    have stays := (Percolator.Oracles.Proofs.EwmaHistory.kept program ewoRun here).2
    have field {α : Type} (f : Percolator.EwmaOracle.Rec.Oracle → α)
        (keeps : ∀ x, f (EwmaOracle.settings x) = f x) : f (oracleAt b k) = f (oracleAt a k) := by
      rw [← keeps (oracleAt b k), show EwmaOracle.settings (oracleAt b k) = _ from stays, keeps]
    have auth := (core_runs_price fed.programs.2.1 (core_view step) fed.market is same').2.1
    have fedB : Fed ewo core b dex mkt k := by
      refine ⟨⟨reachedEwoB, reachedCoreB, fed.programs.2.2⟩, is, hereB, ?_, ?_, ?_, ?_⟩
      · rw [field (·.percProg) (fun _ => rfl), field (·.market) (fun _ => rfl), field (·.dex) (fun _ => rfl),
          field (·.marketId) (fun _ => rfl), same']
        exact fed.names
      · rw [field (·.pdaBump) (fun _ => rfl), auth]
        exact fed.key
      · rw [auth]
        exact fed.alone
      · rw [auth]
        exact fed.own
    refine ⟨fedB, ?_⟩
    have maxMoveStale : (oracleAt b k).ahBandBps = (oracleAt a k).ahBandBps := field (·.ahBandBps) (fun _ => rfl)
    have drift : (oracleAt b k).maxDriftSlots = (oracleAt a k).maxDriftSlots :=
      field (·.maxDriftSlots) (fun _ => rfl)
    rcases thePriceIsTheOracles ewo core a b dex mkt k e runs fed step is same' with
      ⟨mark, slot, _, _, oracle⟩ | ⟨d, o, ran, isK, isM, decides, mark, slot, oracle⟩
    · unfold Kept
      rw [mark, slot, oracle]
      exact kept
    obtain ⟨q, _, decided⟩ := decides
    have m : d.market.before = marketAt a mkt := by
      rw [← ran.2.2.1, ← isM]
      rfl
    have cfg : d.oracle.before = oracleAt a k := by
      rw [← ran.2.2.1, ← isK]
      rfl
    have step' := crank_keeps decided (by
      change InBand d.market.before.markPrice d.oracle.before.lastLivePrice d.oracle.before.ahBandBps
      rw [m, cfg]
      exact kept.1)
    change InBand o.mark o.lastLive d.oracle.before.ahBandBps ∧
      d.c.slot.toNat ≤ o.liveSlot.toNat + d.oracle.before.maxDriftSlots.toNat at step'
    rw [cfg, ran.2.2.1] at step'
    unfold Kept
    rw [mark, slot, oracle]
    exact step'
  | reap _ ih =>
    intro live below reachedEwo reachedCore here inv
    obtain ⟨liveB, belowB, there⟩ := was_there (mkt := mkt) reachedCore (.reap (.nil _)) live below
    have oracle := reaped (k := k) here.1
    refine ih liveB belowB ?_ (BufferPools.Proofs.ShareCore.reached_then reachedCore (.reap (.nil _))) ?_
      fun is same => ?_
    · obtain ⟨p, notSystem, c₀, before, fresh, path⟩ := reachedEwo
      exact ⟨p, notSystem, c₀, _, fresh, Core.Proofs.Never.path_append path (.reap (.nil _))⟩
    · unfold IsOracle
      rw [oracle]
      exact here
    obtain ⟨was, wasSame⟩ := there is same
    obtain ⟨fed, kept⟩ := inv was wasSame
    have sane := Core.Proofs.Never.reached_sane Core.Proofs.Never.opsStep reachedCore
    have holds := (sane.2 dex).2.2.2 mkt (.inr (.inl was))
    have market := reaped holds
    refine ⟨⟨⟨?_, BufferPools.Proofs.ShareCore.reached_then reachedCore (.reap (.nil _)), fed.programs.2.2⟩,
      is, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨p, notSystem, c₀, before, fresh, path⟩ := reachedEwo
      exact ⟨p, notSystem, c₀, _, fresh, Core.Proofs.Never.path_append path (.reap (.nil _))⟩
    all_goals
      unfold Kept IsOracle oracleAt marketAt at *
      rw [oracle]
      try rw [market]
    · exact fed.oracle
    · exact fed.names
    · exact fed.key
    · exact fed.alone
    · exact fed.own
    · exact kept
  | @time a m _ _ slot accts _ ih =>
    intro live below reachedEwo reachedCore here inv
    have corePath : HistoryPath (EntryStep core) a [] m := .time slot accts (.nil _)
    obtain ⟨liveB, belowB, there⟩ := was_there (mkt := mkt) reachedCore corePath live below
    have sameAcct (key : Pubkey) : m.acctOrEmpty key = a.acctOrEmpty key := by
      unfold Chain.acctOrEmpty
      rw [accts]
    have reachedEwoB : Reached EwmaOracle.dispatch ewo m := by
      obtain ⟨p, notSystem, c₀, before, fresh, path⟩ := reachedEwo
      exact ⟨p, notSystem, c₀, _, fresh, Core.Proofs.Never.path_append path (.time slot accts (.nil _))⟩
    have reachedCoreB := BufferPools.Proofs.ShareCore.reached_then reachedCore corePath
    refine ih liveB belowB reachedEwoB reachedCoreB ?_ fun is same => ?_
    · unfold IsOracle
      rw [sameAcct]
      exact here
    obtain ⟨was, wasSame⟩ := there is same
    obtain ⟨fed, kept⟩ := inv was wasSame
    refine ⟨⟨⟨reachedEwoB, reachedCoreB, fed.programs.2.2⟩, is, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals
      unfold Kept IsOracle oracleAt marketAt at *
      simp only [sameAcct]
    · exact fed.oracle
    · exact fed.names
    · exact fed.key
    · exact fed.alone
    · exact fed.own
    · exact kept

/-! ### The start and the end -/

theorem initStartsKept : InitStartsKept := by
  intro d ok not_later
  obtain ⟨⟨bump, _, after⟩, _⟩ := EwmaInit.effect d ok
  rw [after]
  refine ⟨?_, ?_⟩
  · unfold InBand
    change d.market.before.markPrice.toNat ≤ d.market.before.markPrice.toNat + _ ∧
      d.market.before.markPrice.toNat ≤ d.market.before.markPrice.toNat + _
    omega
  · change d.market.before.lastOracleSlot.toNat ≤ d.c.slot.toNat + d.args.maxDrift.toNat
    omega

theorem expiredNeedsAGoodFeed : ExpiredNeedsAGoodFeed := by
  intro x o before late decided
  obtain ⟨takes, _⟩ := Percolator.Oracles.Proofs.EwmaCrankReal.promises.1 x o decided
  rcases takes.2.2.2.2.2.1 with good | ⟨_, _, recent, _⟩
  · exact good
  · unfold Facts.Recent at recent
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ before] at recent
    omega

theorem thenThePriceIsOld : ThenThePriceIsOld := by
  intro c mkt k kept late
  have := kept.2
  omega

theorem promises : Promises :=
  ⟨thePriceIsTheOracles, staysInBandAndInTime, initStartsKept, expiredNeedsAGoodFeed, thenThePriceIsOld⟩

#print axioms promises

end Percolator.Oracles.Proofs.EwmaPriceFromTheOracle

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaPriceFromTheOracle."
