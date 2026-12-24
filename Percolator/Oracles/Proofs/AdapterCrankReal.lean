import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Proofs.PriceAnswers
import Percolator.Oracles.Proofs.AdapterRuns
import Percolator.Oracles.Proofs.AdapterCrankWorks

/-!
# Percolator.Oracles.Proofs.AdapterCrankReal

A crank with the real Core: that Core accepts the price is Core's own promise (`Core.Proofs.PriceAnswers`), used on the
chain that the adapter is cranked on.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterCrankReal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Core.Proofs (RealCall)
open Percolator.Core.Audit.Cranks (Price)
open Percolator.Core.Proofs.PriceAnswers (core_runs)
open Percolator.Core.Audit.PriceAnswers
open Percolator.Oracles.Audit.AdapterCrankProgram
open Percolator.Oracles.Proofs.AdapterRuns

def update : Oracle.Update := ⟨100_000_000, 0, 0⟩

def data : ByteArray := setup FEED_CUSTOM 0 (recorded 1 100 100 100)

/-- A market of Core with no price yet and nobody in it. Its price key is the adapter's address. -/
def coreMarket : ChainAcct :=
  ⟨market, core, 1_000_000, bytes 424 [(0, u32ToLeBytes MAGIC_MARKET), (8, u64 7),
    (16, key AdapterRuns.dex), (48, key authority),
    (Percolator.Rec.Market.maxStalenessOff.toNat, u64 1000), (Percolator.Rec.Market.maxMoveBpsOff.toNat, u64 100),
    (304, u64 K_ZERO), (312, u64 K_ZERO)], false⟩

def start : Chain :=
  { chain [adapterAccount data, coreMarket, ⟨core, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩,
      ⟨authority, systemProgId, 0, ⟨⟨[]⟩⟩, false⟩] with slot := 100 }

/-! ### The price, set by Core -/

def priceCall : Price where
  c := start
  pid := core
  sg := [authority]
  ix := ⟨(callData update).toArray⟩
  metas := metasOf (asked market authority)
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem priceAllowed : priceCall.Allowed := by
  have old : priceCall.mkt.old = coreMarket := rfl
  have before : priceCall.mkt.before = Percolator.Rec.Market.readBytes coreMarket.data := rfl
  have new : priceCall.new = 100_000_000 := by
    change byteArrayReadU64 ⟨(callData update).toArray⟩ 1 = _
    decide +kernel
  have side : priceCall.side = 0 := rfl
  have funding : priceCall.funding = 0 := by
    change (byteArrayReadU64 ⟨(callData update).toArray⟩ 10).toNat = _
    decide +kernel
  have slot : priceCall.c.slot = 100 := rfl
  have oracle : priceCall.oracle.key = authority := rfl
  have signed : priceCall.oracle.signed := List.mem_singleton_self authority
  have writable : priceCall.mkt.writable := by
    change metaIsWritable (metasOf (asked market authority)) market = true
    decide +kernel
  have distinct : priceCall.Distinct := by
    change ([market, authority] : List Pubkey).Nodup
    decide
  have size : priceCall.ix.size = 18 := by
    change (callData update).toArray.size = 18
    decide +kernel
  have record : Percolator.Core.Audit.Cranks.MarketAt priceCall.mkt.old priceCall.pid := by
    rw [old]
    exact ⟨show (1_000_000 : UInt64) ≠ 0 by decide, rfl, by decide +kernel, by decide +kernel⟩
  unfold Price.Allowed
  simp only [Price.diff, Price.budget, Price.fundingCap, Price.gain, Price.step, Price.up, Price.down, Price.kLong,
    Price.kShort, Price.empty, Price.dt, before, new, side, funding, slot, oracle]
  unfold Percolator.Core.Audit.Cranks.Fits
  refine ⟨rfl, distinct, size, writable, signed, record, ?_⟩
  decide +kernel

theorem payment : ∃ r : RealCall, r.program = core ∧ r.data = callData update ∧
    r.accounts = asked market authority ∧ r.start = start ∧
    r.entry = Percolator.Core.program :=
  Percolator.Core.Proofs.PriceAnswers.payment priceCall rfl rfl rfl priceAllowed (by decide +kernel)

/-! ### In general: the crank succeeds with the real Core -/

theorem succeedsWithTheRealCore : SucceedsWithTheRealCore := by
  intro d at_ cpi linked returns policy unlinked c ms sg ix signed bounds op long count unique x u saw ok takes answers
  exact Percolator.Oracles.Proofs.AdapterCrankProgram.works d at_ cpi linked returns policy unlinked c ms sg ix signed
    bounds op long count unique x u saw ok (fun c₁ wrote => answers c₁ wrote takes.1
      (core_runs takes wrote ⟨List.not_mem_nil, List.not_mem_nil⟩))

/-! ### A chain on which all of this holds -/

set_option maxRecDepth 20000 in
theorem realExample : RealExample := by
  obtain ⟨real, isCore, isData, isAccounts, isStart, isEntry⟩ := payment
  have policy : CpiPolicyNested dep.progId real.cpi := by
    refine real.policy (isCore ▸ show core ≠ splTokenProgId by decide) (isCore ▸ show core ≠ systemProgId by decide) ?_
    rw [isAccounts, isStart]
    change ∀ a ∈ asked market authority, a.2.1 = true → (start.acctOrEmpty a.1).owner ≠ pid
    decide +kernel
  have unlinked : PinnedUnlinked [pubkeyToBytes core] := by
    unfold PinnedUnlinked
    decide +kernel
  obtain ⟨x, saw⟩ : ∃ x : Inputs (Fin 4), Saw x start crankMetas [] crankIx pid :=
    ⟨_, Saw.of_inputs (n := 4) (show 4 ≤ crankMetas.length by decide)⟩
  have crankable : ∀ x : Inputs (Fin 4), Saw x start crankMetas [] crankIx pid →
      Crankable x ⟨start.slot, start.unixTimestamp⟩ update := fun x saw => by
    have keys : [adapter, market, authority, core] = [x.key 0, x.key 1, x.key 2, x.key 3] := saw.keys
    simp only [List.cons.injEq, and_true] at keys
    obtain ⟨zero, one, two, three⟩ := keys
    have adp : x.acct 0 = adapterAccount data := by
      rw [saw.acct, ← zero]
      rfl
    have mkt : x.acct 1 = coreMarket := by
      rw [saw.acct, ← one]
      rfl
    have pidIs : x.pid = pid := saw.program
    exact
      { funded := by
          rw [adp]
          exact (show (1_000_000 : UInt64) ≠ 0 by decide)
        adapter := by
          rw [adp, pidIs]
          exact ⟨rfl, by decide +kernel, by decide +kernel⟩
        core := by
          change x.key 3 = byteArrayReadPubkey (x.acct 0).data Rec.Adapter.percProgOff.toNat
          rw [adp, ← three]
          decide +kernel
        named := by
          change x.key 1 = byteArrayReadPubkey (x.acct 0).data Rec.Adapter.marketOff.toNat
          rw [adp, ← one]
          decide +kernel
        sameMarket := by
          change byteArrayReadPubkey (x.acct 1).data Percolator.Rec.Market.dexOff.toNat =
              byteArrayReadPubkey (x.acct 0).data Rec.Adapter.dexOff.toNat ∧ _
          rw [adp, mkt]
          exact ⟨by decide +kernel, by decide +kernel⟩
        market := by
          rw [mkt, ← three]
          exact ⟨rfl, by decide +kernel, by decide +kernel⟩
        held := by
          rw [mkt]
          decide +kernel
        writable := by
          rw [mkt, saw.writable, ← one]
          exact ⟨by decide +kernel, rfl⟩
        authority := by
          rw [adp, pidIs, ← zero, ← two, show
              byteArrayRead (adapterAccount data).data Rec.Adapter.pdaBumpOff.toNat = bump by
            decide +kernel]
          exact authority_signs
        decided := by
          rw [adp, mkt]
          rfl }
  have bounds : AgaveTxBounds start crankMetas [] crankIx := ⟨by decide, by decide +kernel, by decide +kernel⟩
  have opcode : byteArrayRead crankIx 0 = 1 := by decide +kernel
  have long : 1 ≤ crankIx.size := by decide
  have count : 4 ≤ crankMetas.length := by decide
  have unique : ((crankMetas.take 4).map TxAccMeta.key).Nodup := by
    change ([adapter, market, authority, core] : List Pubkey).Nodup
    decide
  have takes : ∀ x : Inputs (Fin 4), Saw x start crankMetas [] crankIx pid →
      CoreWouldTake start pid (x.key 3) (x.key 1) (x.key 2) (callData update) := fun x saw => by
    have keys : [adapter, market, authority, core] = [x.key 0, x.key 1, x.key 2, x.key 3] := saw.keys
    simp only [List.cons.injEq, and_true] at keys
    obtain ⟨-, one, two, three⟩ := keys
    rw [← one, ← two, ← three]
    exact ⟨show core ≠ pid by decide, priceCall, rfl, rfl, rfl, rfl, rfl, priceAllowed⟩
  have answers : ∀ x : Inputs (Fin 4), Saw x start crankMetas [] crankIx pid →
      CoreAnswers real.cpi start pid (x.key 3) (x.key 1) (x.key 2) [] (callData update) := fun x saw c₁ wrote _ _ => by
    have keys : [adapter, market, authority, core] = [x.key 0, x.key 1, x.key 2, x.key 3] := saw.keys
    simp only [List.cons.injEq, and_true] at keys
    obtain ⟨-, one, two, three⟩ := keys
    rw [← one, ← two, ← three, ← isCore, ← isData, ← isAccounts]
    exact real.accepts fun a _ => by
      rw [isStart]
      exact wrote.others a.1 List.not_mem_nil
  have third : x.key 3 = core := by
    have keys : [adapter, market, authority, core] = [x.key 0, x.key 1, x.key 2, x.key 3] := saw.keys
    simp only [List.cons.injEq, and_true] at keys
    exact keys.2.2.2.symm
  have deployed : Deployed (x.key 3) Percolator.Core.program real.cpi [pubkeyToBytes core] := by
    rw [third]
    exact isEntry ▸ isCore ▸ real.deployed
  exact ⟨dep, real.cpi, [pubkeyToBytes core], start, crankMetas, [], crankIx, x, update, rfl, deployed, policy,
    unlinked, (fun _ h => nomatch h), bounds, opcode, long, count, unique, saw, crankable x saw, takes x saw,
    answers x saw⟩

#print axioms succeedsWithTheRealCore
#print axioms realExample

end Percolator.Oracles.Proofs.AdapterCrankReal
