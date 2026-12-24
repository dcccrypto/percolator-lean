import Percolator.HistoryEffect
import Percolator.Oracles.Abi.EwmaOracle
import Percolator.Oracles.Audit.EwmaLatch
import Percolator.Oracles.Proofs.EwmaInit
import Percolator.Oracles.Proofs.EwmaSettleWorks

/-!
# An EWMA oracle from a blank record: `Init`, then `TriggerSettle`

A named example for `SettingsFixed` (there is an oracle) and for `SettlePriceIsFinal` (there is a latched one). That
both instructions succeed, and what they write, follows from their pages. The kernel does not run the program.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaExample
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit Percolator Percolator.EwmaOracle
open Percolator.OracleAdapter Percolator.Oracles.Abi Percolator.Oracles.Audit.EwmaLatch Percolator.HistoryKit
open Percolator.Oracles.Audit.EwmaCrankProgram (see Quoted)

/-- A blank record of the program, a market that takes its prices from the record's authority, and a price feed. -/
def start : Chain :=
  mkChain
    [ (ewoCfgKey,  ⟨ewoCfgKey, ewoPid, 1, mkZeroBytes Rec.Oracle.size.toNat, false⟩)
    , (ewoMktKey,  mkEwoMarketAcct 100_000 100)
    , (ewoLiveKey, mkEwoFeedAcct 110_000 10 210)
    , (ewoPdaKey,  ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩)
    , (ewoPercKey, ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩) ]
    100

/-- Terminal mode, custom feeds, expiry at slot 200. -/
def initIx : ByteArray :=
  ⟨#[0, 0, MODE_TERMINAL, FEED_CUSTOM, FEED_CUSTOM] ++
    ([500, 100, 500, 100_000, 200, 10_000, 500_000, 100, 500].flatMap (u64ToLeBytes ·)).toArray ++
    (List.replicate 64 0).toArray⟩

def initMetas : List TxAccMeta :=
  [⟨ewoCfgKey, true⟩, ⟨ewoPdaKey, false⟩, ⟨ewoPercKey, false⟩, ⟨ewoMktKey, false⟩, ⟨ewoLiveKey, false⟩]

def initCall : Audit.EwmaInit.Init :=
  call EwmaOracle.dispatch ewoPid 0 5 start initMetas [ewoCfgKey] initIx (by decide)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

/-- The record that `Init` writes: the authority has the bump 255, and the market's funding decays in 200 slots. -/
def oracle : ChainAcct :=
  let words := (Rec.Oracle.init (initCall.record ewoPdaBump 200)).words
  ⟨ewoCfgKey, ewoPid, 1, applyFast (mkZeroBytes Rec.Oracle.size.toNat) words, false⟩

def made : Chain := update start [oracle]

/-- The chain after `Init`, at slot 220. -/
def later : Chain := { made with slot := 220 }

/-- Nobody's address is off the curve here, and everybody can sign. -/
def dep : Deployment := Deployment.anyone ewoPid EwmaOracle.dispatch (fun _ => False) (fun _ => False)

deriving instance DecidableEq for Except
deriving instance DecidableEq for Oracle.Seen

theorem init_plan : (initPlan initCall.args initCall.mkt).eval = .ok 200 := by decide +kernel

theorem init_ok : initCall.ok := by
  refine (EwmaInit.whoCan initCall).mpr
    ⟨?_, ?_, ?_, ?_, ⟨_, init_plan⟩, ?_, ?_, canonical ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals facts!

/-- What an `Init` leaves, once its bump and its decay are known. -/
theorem init_writes (d : Audit.EwmaInit.Init) (ok : d.ok) {bump : UInt8} {decay : UInt64}
    (plan : (initPlan d.args d.mkt).eval = .ok decay)
    (known : (tryFindPda (Audit.EwmaInit.seeds d.oracle.key) (pubkeyToBytes d.pid)).map (·.2) = some bump)
    (live : (d.c.acctOrEmpty d.oracle.key).lamports ≠ 0) :
    d.committed.acctOrEmpty d.oracle.key = { d.c.acctOrEmpty d.oracle.key with
      data := applyFast (d.c.acctOrEmpty d.oracle.key).data (Rec.Oracle.init (d.record bump decay)).words } ∧
    d.OnlyChanges [d.oracle.key] := by
  obtain ⟨_, bump', decay', r⟩ := EwmaInit.ran d ok
  obtain rfl : decay' = decay := Except.ok.inj (r.planned.symm.trans plan)
  obtain rfl : bump' = bump := by
    rw [r.canonical] at known
    exact Option.some.inj known
  have wrote := r.wrote
  rw [r.record] at wrote
  have wrote : WroteBut _ _ _ _ [] := .of_agree wrote (fun _ _ => rfl) wrote.slot
  exact ⟨wrote_at wrote (List.Mem.head _) List.not_mem_nil live, Attempt.onlyChanges wrote (by simp) (by simp)⟩

theorem init_leaves : initCall.committed = made := by
  obtain ⟨now, only⟩ := init_writes initCall init_ok init_plan (bump := ewoPdaBump) (by decide +kernel)
    (by decide +kernel)
  refine committed_update init_ok ?_ only (by decide)
  exact List.forall_mem_cons.mpr ⟨now, nofun⟩

theorem toLater : ∃ history, HistoryPath (EntryStep dep) start history later := by
  have step := (stepped (dep := dep) initCall rfl init_ok rfl fun _ _ => .inl ⟨trivial, id⟩).2
  rw [init_leaves] at step
  exact ⟨_, .entry step (waited made (by decide) (.nil _))⟩

/-- The premise of `SettingsFixed`: an oracle, made by `Init`. -/
theorem madeOracle : IsOracle dep.progId ewoCfgKey later :=
  ⟨oracle, rfl, by decide +kernel⟩

/-! ### The settlement -/

theorem settle_fits : AgaveTxBounds later ewoSettleMetas [] ewoSettleIx :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

/-- What the program sees when an oracle settles by a feed of this `kind` on the chain `c`. -/
def seen (c : Chain) (kind : UInt8) : Query.Inputs (Fin 4) :=
  seenBy c ewoSettleMetas [] ⟨#[2, kind]⟩ ewoPid fun i => [ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPercKey][i]

/-- A settlement that is allowed by what the program sees is a step of the chain. -/
theorem settles {c : Chain} {kind : UInt8} {quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop} {q : Quote}
    (works : Audit.EwmaSettle.SettleWorks kind quoted) (fits : AgaveTxBounds c ewoSettleMetas [] ⟨#[2, kind]⟩)
    (feed : ∀ rest, quoted { seen c kind with rest } ⟨c.slot, c.unixTimestamp⟩ q)
    (all : Audit.EwmaSettle.Allowed (fun _ _ _ => True) (seen c kind) ⟨c.slot, c.unixTimestamp⟩ q) :
    ∃ c', EntryStep dep c (.ours ewoSettleMetas [] ⟨#[2, kind]⟩ []) c' := by
  refine works dep rfl defaultCpiHandler [] (fun _ _ => none) (defaultCpiHandler_satisfies_cpiPolicyNested _)
    unlinked_nil c ewoSettleMetas [] _ (fun _ listed => absurd listed List.not_mem_nil) fits rfl rfl (Nat.le_refl 2)
    (by decide) (by decide) fun x saw => ⟨q, (sees saw (rfl : _ = List.ofFn (seen c kind).key)).symm ▸ ?_⟩
  exact ⟨all.writable, all.owned, all.funded, all.size, all.magic, all.terminal, all.live, all.program, all.market,
    all.sameMarket,
    all.marketOwner, all.marketFunded, all.marketSize, all.marketMagic, all.marketActive, all.expired, feed _,
    all.fresh, all.inRange, all.narrow, all.low, all.high⟩

/-- The feed says 110,000 with a confidence of 10, at slot 210. -/
theorem feed_says : (see FEED_CUSTOM (2 : Fin 4) false (.field 0 Rec.Oracle.settleFeedIdOff)
    ⟨later.slot, later.unixTimestamp⟩).eval (seen later FEED_CUSTOM) = .ok ⟨true, true, 210, 210, 110_000, 10⟩ := by
  decide +kernel

theorem quoted : Audit.EwmaSettle.FeedQuoted FEED_CUSTOM (seen later FEED_CUSTOM) ⟨later.slot, later.unixTimestamp⟩
    ⟨true, 110_000, 10⟩ := by
  refine ⟨?_, _, feed_says, ?_⟩
  · unfold Audit.EwmaSettle.Pinned
    decide +kernel
  · unfold Quoted
    decide +kernel

/-- The oracle with the price of the feed. It is settling, because the market is at another price. -/
def settledOracle : ChainAcct :=
  let mark := byteArrayReadU64 ((seen later FEED_CUSTOM).acct 1).data Percolator.Rec.Market.markPriceOff.toNat
  { oracle with
    data := applyFast oracle.data (Writes.nil
      |>.put Rec.Oracle.settledPriceOff 110_000
      |>.put 0 (patchStateWord0 (byteArrayReadU64 oracle.data 0)
        (if (110_000 : UInt64) == mark then STATE_TERMINATED else STATE_SETTLING))).words }

/-- The premise of `SettlePriceIsFinal`: the same oracle, settled at the feed's price. -/
theorem latched : ∃ settled history, HistoryPath (EntryStep dep) start history settled ∧
    Latched dep.progId ewoCfgKey 110_000 settled := by
  obtain ⟨settled, step⟩ := settles EwmaSettle.customWorks settle_fits (fun _ => quoted)
    (by constructor <;> first | exact True.intro | decide +kernel)
  obtain ⟨history, path⟩ := toLater
  refine ⟨settled, _, append path (.entry step (.nil _)), ?_⟩
  obtain ⟨x, q, saw, allowed, -, wrote⟩ := EwmaSettle.custom _ _ _ _ _ _ _ settle_fits step.ranCalling.2 (by decide)
    (by decide)
  rw [sees saw (rfl : _ = List.ofFn (seen later FEED_CUSTOM).key)] at allowed wrote
  obtain ⟨-, s, says, -, -, -, price, -⟩ := allowed.feed
  obtain rfl := Except.ok.inj (feed_says.symm.trans says)
  rw [price] at wrote
  have written := wrote.written _ (List.Mem.head _) oracle rfl
  rw [TypedRecord.afterWrites_eq, apply_fast] at written
  exact ⟨settledOracle, written, by decide +kernel⟩

#print axioms toLater
#print axioms madeOracle
#print axioms latched

end Percolator.Oracles.Proofs.EwmaExample
