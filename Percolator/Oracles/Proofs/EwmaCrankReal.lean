import Percolator.Core.Proofs.PriceAnswers
import Percolator.Oracles.Proofs.EwmaCrankWorks
import Percolator.Oracles.Abi.EwmaOracle

/-!
# Percolator.Oracles.Proofs.EwmaCrankReal

An EWMA oracle's crank with the real Core: that Core accepts the price is Core's own promise
(`Core.Proofs.PriceAnswers`), used on chains that the oracle is cranked on.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankReal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit LeanSVM.Verify.DslPdaQuery
open Percolator Percolator.Oracle Percolator.EwmaOracle Percolator.OracleAdapter Percolator.Oracles.Abi
open Percolator.Core.Audit.Cranks (Price)
open Percolator.Core.Proofs (RealCall)
open Percolator.Core.Proofs.PriceAnswers (core_runs)
open Percolator.Core.Audit.PriceAnswers
open Percolator.Oracles.Audit.EwmaCrankProgram
open Percolator.Oracles.Proofs.EwmaCrankProgram

theorem of_works {kind state : UInt8}
    {quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop}
    (works : Works kind state quoted) : SucceedsWithTheRealCore kind state quoted := by
  intro d at_ cpi linked returns policy unlinked c ms sg ix signed bounds op isKind long count unique x q o saw ok
    takes answers
  refine works d at_ cpi linked returns policy unlinked c ms sg ix signed bounds op isKind long count unique x q o saw
    ok (fun c₁ wrote => answers c₁ wrote takes.1 (core_runs takes wrote ?_))
  have listed : ([x.key 0, x.key 1, x.key 2, x.key 3, x.key 4] : List Pubkey).Nodup := by
    have keys := saw.keys
    rw [keys] at unique
    exact unique
  obtain ⟨first, -⟩ := List.nodup_cons.mp listed
  exact ⟨fun m => first (List.mem_singleton.mp m ▸ List.mem_cons_self ..),
    fun m => first (List.mem_singleton.mp m ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩

theorem everyKindWorksWithTheRealCore : EveryKindWorksWithTheRealCore :=
  ⟨of_works customWorks, of_works pythWorks, of_works chainlinkWorks, of_works switchboardWorks,
    of_works settlingWorks⟩

/-! ### Chains on which all of this holds: one with a feed, one settling -/

/-- A market of Core at the address that the oracle names, with nobody in it. Its price key is the oracle's
address. -/
def coreMarket (mark : UInt64) : ChainAcct :=
  ⟨ewoMktKey, ewoPercKey, 1_000_000, ⟨⟨(List.range 424).map fun i =>
    ([(0, u32ToLeBytes MAGIC_MARKET), (48, pubkeyToBytes ewoPdaKey),
      (Percolator.Rec.Market.markPriceOff.toNat, u64ToLeBytes mark),
      (Percolator.Rec.Market.maxStalenessOff.toNat, u64ToLeBytes 1000),
      (Percolator.Rec.Market.maxMoveBpsOff.toNat, u64ToLeBytes 100),
      (304, u64ToLeBytes K_ZERO), (312, u64ToLeBytes K_ZERO)].findSome?
        fun f => if f.1 ≤ i then f.2[i - f.1]? else none).getD 0⟩⟩, false⟩

def chainOf (oracle market : ChainAcct) : Chain :=
  mkChain
    [ (ewoCfgKey,  oracle),
      (ewoMktKey,  market),
      (ewoLiveKey, mkEwoFeedAcct 110_000 10 210),
      (ewoPdaKey,  ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩),
      (ewoPercKey, ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩) ]
    220

/-- A live oracle with a Custom feed that was published ten slots ago. -/
def liveOracle : ChainAcct := mkInitEwmaAcct STATE_LIVE MODE_TERMINAL 1000 0

/-- An oracle that is settling its market at 105000. -/
def settlingOracle : ChainAcct := mkInitEwmaAcct STATE_SETTLING MODE_TERMINAL 200 105_000

def priceCall (c : Chain) (o : CrankOut)
    (fits : AgaveTxBounds c (metasOf (asked ewoMktKey ewoPdaKey)) [ewoPdaKey] ⟨(callData o).toArray⟩)
    (op : 0 < (callData o).toArray.size ∧ byteArrayRead ⟨(callData o).toArray⟩ 0 = IxOp.updateOracle) : Price where
  c := c
  pid := ewoPercKey
  sg := [ewoPdaKey]
  ix := ⟨(callData o).toArray⟩
  metas := metasOf (asked ewoMktKey ewoPdaKey)
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := fits
  opcode := op
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def ewoMetas : List TxAccMeta := ewoCrankMetas

/-- Nobody's address is off the curve here, and everybody can sign. -/
def dep : Deployment := Deployment.anyone ewoPid EwmaOracle.dispatch (fun _ => False) (fun _ => False)

/-- An example of one kind, from the facts about its oracle, its market and its call to Core. -/
theorem example_of {kind state : UInt8}
    {quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop}
    (oracle market : ChainAcct) (q : Quote) (o : CrankOut) (p : Price)
    (isChain : p.c = chainOf oracle market) (core : p.pid = ewoPercKey) (signs : p.sg = [ewoPdaKey])
    (data : p.ix = ⟨(callData o).toArray⟩) (metas : p.metas = metasOf (asked ewoMktKey ewoPdaKey))
    (allowed : p.Allowed)
    (small : ∀ a ∈ asked ewoMktKey ewoPdaKey,
      (p.c.acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (apart : ∀ a ∈ asked ewoMktKey ewoPdaKey, a.2.1 = true → (p.c.acctOrEmpty a.1).owner ≠ ewoPid)
    (bounds : AgaveTxBounds (chainOf oracle market) ewoMetas [] ⟨#[1, kind]⟩)
    (crankable : ∀ x : Inputs (Fin 5), Saw x (chainOf oracle market) ewoMetas [] ⟨#[1, kind]⟩ ewoPid →
      x.key 0 = ewoCfgKey → x.key 1 = ewoMktKey → x.key 2 = ewoLiveKey → x.key 3 = ewoPdaKey → x.key 4 = ewoPercKey →
      Crankable state quoted x ⟨(chainOf oracle market).slot, (chainOf oracle market).unixTimestamp⟩ q o) :
    RealExample kind state quoted := by
  obtain ⟨real, isCore, isData, isAccounts, isStart, isEntry⟩ :=
    Percolator.Core.Proofs.PriceAnswers.payment p signs data metas allowed small
  rw [core] at isCore
  rw [isChain] at isStart apart
  have policy : CpiPolicyNested ewoPid real.cpi := by
    refine real.policy (isCore ▸ show ewoPercKey ≠ splTokenProgId by decide)
      (isCore ▸ show ewoPercKey ≠ systemProgId by decide) ?_
    rw [isAccounts, isStart]
    exact apart
  have unlinked : PinnedUnlinked [pubkeyToBytes ewoPercKey] := by
    unfold PinnedUnlinked
    decide +kernel
  obtain ⟨x, saw⟩ : ∃ x : Inputs (Fin 5), Saw x (chainOf oracle market) ewoMetas [] ⟨#[1, kind]⟩ ewoPid :=
    ⟨_, Saw.of_inputs (n := 5) (show 5 ≤ ewoMetas.length by decide)⟩
  have keys : [ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPdaKey, ewoPercKey] =
      [x.key 0, x.key 1, x.key 2, x.key 3, x.key 4] := saw.keys
  simp only [List.cons.injEq, and_true] at keys
  obtain ⟨zero, one, two, three, four⟩ := keys
  have deployed : Deployed (x.key 4) Percolator.Core.program real.cpi [pubkeyToBytes ewoPercKey] := by
    rw [← four]
    exact isEntry ▸ isCore ▸ real.deployed
  have takes : CoreWouldTake (chainOf oracle market) ewoPid (x.key 4) (x.key 1) (x.key 3) (callData o) := by
    rw [← one, ← three, ← four]
    exact ⟨show ewoPercKey ≠ ewoPid by decide, p, isChain, core, signs, data, metas, allowed⟩
  have answers : CoreAnswers real.cpi (chainOf oracle market) ewoPid (x.key 4) (x.key 1) (x.key 3)
      (written x (chainOf oracle market).slot state o) (callData o) := fun c₁ wrote _ _ => by
    rw [← one, ← three, ← four, ← isCore, ← isData, ← isAccounts]
    refine real.accepts fun a member => ?_
    rw [isStart]
    refine wrote.others a.1 fun listed => ?_
    have cfgKey : a.1 = ewoCfgKey := (List.mem_singleton.mp listed).trans zero.symm
    rw [isAccounts] at member
    rcases List.mem_cons.mp member with here | member
    · rw [here] at cfgKey
      exact absurd cfgKey (show ewoMktKey ≠ ewoCfgKey by decide)
    · rw [List.mem_singleton.mp member] at cfgKey
      exact absurd cfgKey (show ewoPdaKey ≠ ewoCfgKey by decide +kernel)
  exact ⟨dep, real.cpi, [pubkeyToBytes ewoPercKey], chainOf oracle market, ewoMetas, [], ⟨#[1, kind]⟩, x, q, o, rfl,
    deployed, policy, unlinked, (fun _ h => nomatch h), bounds, rfl, rfl, Nat.le_refl 2,
    (show 5 ≤ ewoMetas.length by decide),
    (show ([ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPdaKey, ewoPercKey] : List Pubkey).Nodup by decide +kernel),
    saw, crankable x saw zero.symm one.symm two.symm three.symm four.symm, takes, answers⟩

/-- The two chains: a live oracle that takes its feed's price, and a settling one. -/
def decisionOf (settling : Bool) : CrankOut :=
  if settling then ⟨105_000, false, 100_000, true⟩ else ⟨110_000, true, 110_000, false⟩

def marketOf (settling : Bool) : ChainAcct := coreMarket (if settling then 100_000 else 0)

def oracleOf (settling : Bool) : ChainAcct := if settling then settlingOracle else liveOracle

def callOf (settling : Bool) : Price :=
  priceCall (chainOf (oracleOf settling) (marketOf settling)) (decisionOf settling)
    (by cases settling
        all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)
    (by cases settling
        all_goals exact ⟨by decide +kernel, by decide +kernel⟩)

theorem call_allowed (settling : Bool) : (callOf settling).Allowed := by
  have old : (callOf settling).mkt.old = marketOf settling := by
    cases settling
    all_goals rfl
  have before : (callOf settling).mkt.before = Percolator.Rec.Market.readBytes (marketOf settling).data := by
    cases settling
    all_goals rfl
  have new : (callOf settling).new = (decisionOf settling).mark := by
    change byteArrayReadU64 ⟨(callData (decisionOf settling)).toArray⟩ 1 = _
    cases settling
    all_goals decide +kernel
  have side : (callOf settling).side = 0 := rfl
  have funding : (callOf settling).funding = 0 := by
    change (byteArrayReadU64 ⟨(callData (decisionOf settling)).toArray⟩ 10).toNat = _
    cases settling
    all_goals decide +kernel
  have slot : (callOf settling).c.slot = 220 := rfl
  have oracle : (callOf settling).oracle.key = ewoPdaKey := rfl
  have signed : (callOf settling).oracle.signed := List.mem_singleton_self ewoPdaKey
  have writable : (callOf settling).mkt.writable := by
    change metaIsWritable (metasOf (asked ewoMktKey ewoPdaKey)) ewoMktKey = true
    decide +kernel
  have distinct : (callOf settling).Distinct := by
    change ([ewoMktKey, ewoPdaKey] : List Pubkey).Nodup
    decide
  have size : (callOf settling).ix.size = 18 := by
    change (callData (decisionOf settling)).toArray.size = 18
    cases settling
    all_goals decide +kernel
  have record : Percolator.Core.Audit.Cranks.MarketAt (callOf settling).mkt.old (callOf settling).pid := by
    rw [old]
    cases settling
    all_goals exact ⟨show (1_000_000 : UInt64) ≠ 0 by decide, rfl, by decide +kernel, by decide +kernel⟩
  unfold Price.Allowed
  simp only [Price.diff, Price.budget, Price.fundingCap, Price.gain, Price.step, Price.up, Price.down, Price.kLong,
    Price.kShort, Price.empty, Price.dt, before, new, side, funding, slot, oracle]
  unfold Percolator.Core.Audit.Cranks.Fits
  refine ⟨rfl, distinct, size, writable, signed, record, ?_⟩
  cases settling
  all_goals decide +kernel

/-- What both oracles share: the accounts, the market, and the signing address. -/
theorem crankable_of (settling : Bool) {state : UInt8}
    {quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop}
    {q : Quote} {ix : ByteArray} {x : Inputs (Fin 5)}
    (saw : Saw x (chainOf (oracleOf settling) (marketOf settling)) ewoMetas [] ix ewoPid)
    (zero : x.key 0 = ewoCfgKey) (one : x.key 1 = ewoMktKey) (three : x.key 3 = ewoPdaKey) (four : x.key 4 = ewoPercKey)
    (inState : byteArrayRead (oracleOf settling).data Rec.Oracle.stateOff.toNat = state)
    (feed : quoted x ⟨220, (chainOf (oracleOf settling) (marketOf settling)).unixTimestamp⟩
      (cfgOf (oracleOf settling).data) q)
    (decided : (crankPlan ⟨state, cfgOf (oracleOf settling).data, mktOf (marketOf settling).data, 220, q⟩).eval =
      .ok (decisionOf settling)) :
    Crankable state quoted x ⟨(chainOf (oracleOf settling) (marketOf settling)).slot,
      (chainOf (oracleOf settling) (marketOf settling)).unixTimestamp⟩ q (decisionOf settling) := by
  have cfg : x.acct 0 = oracleOf settling := by
    rw [saw.acct, zero]
    cases settling
    all_goals rfl
  have mkt : x.acct 1 = marketOf settling := by
    rw [saw.acct, one]
    cases settling
    all_goals rfl
  have pidIs : x.pid = ewoPid := saw.program
  exact
    { writable := by
        rw [saw.writable, zero]
        decide +kernel
      funded := by
        rw [cfg]
        cases settling
        all_goals exact (show (1 : UInt64) ≠ 0 by decide)
      oracle := by
        rw [cfg, pidIs]
        cases settling
        all_goals exact ⟨rfl, by decide +kernel, by decide +kernel⟩
      inState := by
        rw [cfg]
        exact inState
      core := by
        change x.key 4 = byteArrayReadPubkey (x.acct 0).data Rec.Oracle.percProgOff.toNat
        rw [cfg, four]
        cases settling
        all_goals decide +kernel
      named := by
        change x.key 1 = byteArrayReadPubkey (x.acct 0).data Rec.Oracle.marketOff.toNat
        rw [cfg, one]
        cases settling
        all_goals decide +kernel
      sameMarket := by
        change byteArrayReadPubkey (x.acct 1).data Percolator.Rec.Market.dexOff.toNat =
            byteArrayReadPubkey (x.acct 0).data Rec.Oracle.dexOff.toNat ∧ _
        rw [cfg, mkt]
        cases settling
        all_goals exact ⟨by decide +kernel, by decide +kernel⟩
      market := by
        rw [mkt, four]
        cases settling
        all_goals exact ⟨rfl, by decide +kernel, by decide +kernel⟩
      held := by
        rw [mkt]
        cases settling
        all_goals decide +kernel
      open_ := by
        rw [mkt, saw.writable, one]
        cases settling
        all_goals exact ⟨by decide +kernel, rfl⟩
      authority := by
        rw [cfg, pidIs, zero, three, show byteArrayRead (oracleOf settling).data
            Rec.Oracle.pdaBumpOff.toNat = ewoPdaBump by
          cases settling
          all_goals decide +kernel]
        unfold CanonicalBump
        decide +kernel
      feed := by
        rw [cfg]
        exact feed
      decided := by
        rw [cfg, mkt]
        exact decided }

set_option maxRecDepth 20000 in
theorem realCustom : RealExample FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM) := by
  refine example_of liveOracle (marketOf false) ⟨true, 110_000, 10⟩ (decisionOf false) (callOf false) rfl rfl rfl rfl
    rfl (call_allowed false) (by decide +kernel) (by decide +kernel) ⟨by decide, by decide +kernel, by decide +kernel⟩
    (fun x saw zero one two three four => ?_)
  have cfg : x.acct 0 = liveOracle := by
    rw [saw.acct, zero]
    rfl
  have source : x.acct 2 = mkEwoFeedAcct 110_000 10 210 := by
    rw [saw.acct, two]
    rfl
  refine crankable_of false saw zero one three four (by decide +kernel) ⟨⟨?_, ?_, ?_⟩, ?_⟩ rfl
  · rw [cfg]
    decide +kernel
  · change x.key 2 = byteArrayReadPubkey (x.acct 0).data Rec.Oracle.liveFeedOff.toNat
    rw [cfg, two]
    decide +kernel
  · change (x.acct 2).owner = byteArrayReadPubkey (x.acct 0).data Rec.Oracle.liveFeedOwnerOff.toNat
    rw [cfg, source]
    decide +kernel
  · refine ⟨⟨true, true, 210, 210, 110_000, 10⟩, ?_, ?_⟩
    · unfold see
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      unfold Percolator.Oracle.seeCustom
      svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
      rw [source, Percolator.Oracle.Seen.mk.injEq]
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel⟩
    · unfold Quoted
      decide +kernel

set_option maxRecDepth 20000 in
theorem realSettling : RealExample KIND_SETTLING STATE_SETTLING NoQuote := by
  refine example_of settlingOracle (marketOf true) ⟨false, 0, 0⟩ (decisionOf true) (callOf true) rfl rfl rfl rfl rfl
    (call_allowed true) (by decide +kernel) (by decide +kernel) ⟨by decide, by decide +kernel, by decide +kernel⟩
    (fun x saw zero one _ three four => ?_)
  exact crankable_of true saw zero one three four (by decide +kernel) rfl rfl

theorem realExamples : RealExamples := ⟨realCustom, realSettling⟩

end Percolator.Oracles.Proofs.EwmaCrankReal
