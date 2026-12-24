import Percolator.Insurance.Proofs.DepositExamples
import Percolator.Insurance.Proofs.History

/-!
# An example history

Somebody makes an insurance pool, and a deposit into a new receipt follows. Core is a stand-in here, that accepts and
moves no money. That both calls succeed, and what they leave, follows from their promises.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.HistoryExample
open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.CallRecordTest
open Percolator.InsuranceModule Percolator.Insurance.Abi Percolator.Insurance.Audit
open Percolator.InsuranceModule.Rec (Pool Receipt)
open Percolator.Insurance.Proofs.DepositExamples (source vault takes)

/-- `c` with the accounts `new`. -/
def update (c : Chain) (new : List ChainAcct) : Chain :=
  { c with
    accts := fun k => (new.find? fun a => a.key == k).or (c.accts k)
    keysConsistent := fun k a h => by
      cases found : new.find? fun a => a.key == k with
      | none =>
        rw [found] at h
        exact c.keysConsistent k a h
      | some b =>
        rw [found] at h
        obtain rfl := Option.some.inj h
        simpa using List.find?_some found }

/-- Everybody can sign. -/
def dep : Deployment := Deployment.anyone insPid dispatch
  (fun k => Ed25519.isOffCurveBytes (pubkeyToBytes k) = true) fun _ => False

/-- A successful call that keys on the curve sign is a step of a history. -/
theorem step {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ours : d.pid = insPid) (ok : d.ok)
    (keys : ∀ k ∈ d.sg, Ed25519.isOffCurveBytes (pubkeyToBytes k) = false) :
    ∃ e, EntryStep dep d.c e d.committed := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have policy : CpiPolicyNested dep.progId d.cpi := by
    have := d.policy
    rwa [ours] at this
  refine ⟨.ours d.metas d.sg d.ix post.cpiCalls, committed ▸ ?_⟩
  refine .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) policy
    (fun k listed => .inl ⟨trivial, fun off => Bool.noConfusion ((keys k listed).symm.trans off)⟩) d.fits d.unlinked
    ?_ rfl
  have start : d.start = { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
      linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } := rfl
  rw [ours] at start
  rw [← run, start]
  rfl

/-! ### The accounts -/

/-- Addresses on the curve, so somebody can hold their private keys. -/
abbrev receipt : Pubkey := ⟨121, 122, 123, 127⟩
abbrev owner : Pubkey := ⟨121, 122, 123, 128⟩

/-- An active market that names the pool, with 10,000 of insurance. -/
def market : ChainAcct :=
  { DepositExamples.marketAccount with
    data := patchBytes DepositExamples.marketAccount.data Percolator.Rec.Market.insuranceAuthOff.toNat
      (pubkeyToBytes insNewPoolKey) }

def others : List ChainAcct :=
  [mkSysAcct insNewPoolKey 0, mkSysAcct insPayerKey 5_000_000, market, mkInsDexAcct, mkMintAcct, mkCoreProgAcct,
   mkSysProgAcct, mkSysAcct owner 1, mkSysAcct source 1, mkSysAcct vault 1]

/-- The accounts before. `who` owns the one that will be the receipt. -/
def world (who : Pubkey) : Chain :=
  update (mkInsChain 200 others) [⟨receipt, who, 1_500_000, mkZeroBytes 128, false⟩]

/-- The account is not the program's yet. Then the System program gives it to it. -/
theorem given : EntryStep dep (world systemProgId) (.other systemProgId) (world insPid) := by
  have same (k : Pubkey) (away : k ≠ receipt) (who : Pubkey) :
      (world who).accts k = (world systemProgId).accts k := by
    simp only [world, update, List.find?_cons, beq_false_of_ne (Ne.symm away), List.find?_nil]
  have here (who : Pubkey) : (world who).accts receipt = some ⟨receipt, who, 1_500_000, mkZeroBytes 128, false⟩ := rfl
  refine .other (by decide) ⟨Nat.le_refl _, fun k a found foreign => ?_, fun target k b _ before found owned i _ => ?_,
    fun token => absurd token (by decide)⟩ rfl
  · by_cases at_ : k = receipt
    · subst at_
      obtain rfl := Option.some.inj ((here _).symm.trans found)
      exact absurd rfl foreign
    · exact ⟨a.lamports, Nat.le_refl _, (same k at_ _).trans found⟩
  · by_cases at_ : k = receipt
    · subst at_
      obtain rfl := Option.some.inj ((here _).symm.trans found)
      exact byteArrayRead_mkZeroBytes 128 i
    · rw [same k at_] at found
      rcases before with none_ | ⟨a, was, other⟩
      · exact nomatch none_.symm.trans found
      · obtain rfl := Option.some.inj (was.symm.trans found)
        exact absurd owned other

theorem unowned (k : Pubkey) : ((world systemProgId).acctOrEmpty k).owner ≠ insPid := by
  have all : ∀ a ∈ [⟨receipt, systemProgId, 1_500_000, mkZeroBytes 128, false⟩] ++ others, a.owner ≠ insPid := by
    decide +kernel
  cases found : (world systemProgId).accts k with
  | none =>
    simp only [Chain.acctOrEmpty, found]
    decide
  | some a =>
    simp only [Chain.acctOrEmpty, found]
    refine all a ?_
    simp only [world, update, mkInsChain, mkChain, Option.or_eq_some_iff] at found
    rcases found with new | ⟨-, old⟩
    · exact List.mem_append_left _ (List.mem_of_find?_eq_some new)
    · obtain ⟨e, seen, rfl⟩ := Option.map_eq_some_iff.mp old
      obtain ⟨b, listed, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some seen)
      exact List.mem_append_right _ listed

/-! ### The pool is made -/

def make : InitPoolCall .insurance :=
  { InitPoolPromises.example_ .insurance false with
    c := world insPid
    fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 7 ≤ _ by decide) (by decide) fun m member =>
      Nat.le_trans (by
        revert m
        decide +kernel : ((world insPid).acctOrEmpty m.key).data.size ≤ 10_000) (by decide) }

theorem make_ok : make.ok := by
  have onChain : make.OnChain := by
    unfold InitPoolCall.OnChain UsualRent
    decide +kernel
  refine (InitPoolPromises.promises.1.2 _ make onChain).mpr ?_
  unfold InitPoolCall.Allowed Attempt.Distinct IsRecord Core.Audit.InitDex.Money Unused CanPay
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨254, ?_⟩, ?_, ?_, ⟨?_, ?_, fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  case refine_11 => exact show metaIsWritable make.metas make.pool.key = true by decide +kernel
  case refine_13 => exact show make.payer.key ∈ make.sg by decide +kernel
  case refine_14 => exact show metaIsWritable make.metas make.payer.key = true by decide +kernel
  case refine_10 =>
    unfold CanonicalBump
    decide +kernel
  all_goals decide +kernel

/-! ### The deposit -/

def metas : List TxAccMeta :=
  [⟨insNewPoolKey, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨insDexKey, true⟩, ⟨insMktKey, true⟩, ⟨source, true⟩,
   ⟨insMintKey, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩, ⟨insCoreProgKey, false⟩]

/-- `InitPool` changed only the pool and who paid for it. -/
theorem same {k : Pubkey} (pool : k ≠ insNewPoolKey) (payer : k ≠ insPayerKey) :
    make.committed.acctOrEmpty k = (world insPid).acctOrEmpty k :=
  (InitPoolPromises.promises.2.2.1 _ make make_ok).1 k (by
    change k ∉ [insPayerKey, insNewPoolKey]
    simp [pool, payer])

theorem pool_made : IsRecord (make.committed.acctOrEmpty insNewPoolKey) insPid Pool.size Pool.marker ∧
    ∃ bump, Pool.readBytes (make.committed.acctOrEmpty insNewPoolKey).data =
      { Pool.readBytes ByteArray.empty with
        bump, poolKind := 0, cooldownSlots := 0, totalShares := 0, percolatorProg := insCoreProgKey
        dex := insDexKey, market := insMktKey, quoteMint := insMintKey, withdrawDelaySlots := 100
        marketId := insMktId } := by
  obtain ⟨_, is, bump, _, new⟩ := InitPoolPromises.promises.2.1 _ make make_ok
  have there : make.committed.acctOrEmpty insNewPoolKey = make.pool.new :=
    History.committed_of (k := insNewPoolKey) make make_ok is
  rw [there]
  refine ⟨is, bump, new.trans ?_⟩
  have cooldown : make.cooldown = 0 := by decide +kernel
  have delay : make.delay = 100 := by decide +kernel
  have id_ : make.mkt.before.marketId = insMktId := by decide +kernel
  rw [cooldown, delay, id_]
  rfl

theorem small (m : TxAccMeta) (member : m ∈ metas) : (make.committed.acctOrEmpty m.key).data.size ≤ 10_000 := by
  by_cases pool : m.key = insNewPoolKey
  · rw [pool, pool_made.1.2.2.1]
    decide
  · have payer : m.key ≠ insPayerKey := by
      revert m
      decide
    rw [same pool payer]
    clear pool payer
    revert m
    decide +kernel

/-- The owner pays 5,000 into the new receipt and gets 4,000 shares. -/
def pay : Audit.Deposit :=
  { DepositExamples.attempt true with
    c := make.committed
    sg := [owner, receipt]
    metas := metas
    enough := Nat.le_refl 10
    fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m member =>
      Nat.le_trans (small m member) (by decide) }

theorem pay_allowed : pay.Allowed := by
  obtain ⟨is, bump, fields⟩ := pool_made
  have pool : pay.pool.before = _ := fields
  have receipt_ : pay.receipt.old = (world insPid).acctOrEmpty receipt := same (k := receipt) (by decide) (by decide)
  have market_ : pay.mkt.old = (world insPid).acctOrEmpty insMktKey := same (k := insMktKey) (by decide) (by decide)
  have receipt' : pay.receipt.before = Receipt.readBytes ((world insPid).acctOrEmpty receipt).data := by
    rw [← receipt_]
    rfl
  have market' : pay.mkt.before = Percolator.Rec.Market.readBytes ((world insPid).acctOrEmpty insMktKey).data := by
    rw [← market_]
    rfl
  have none_ : pay.total = 0 := by
    unfold Deposit.total
    rw [pool]
    rfl
  have cash : pay.cash = 10_000 := by
    unfold Deposit.cash
    rw [pool, market', ite_eq_left rfl]
    decide +kernel
  have amount : pay.amount = 5_000 := by decide +kernel
  have minted : pay.minted = 4_000 := by
    unfold Deposit.minted
    rw [ite_eq_left none_, amount]
  have total : pay.newTotal = 15_000 := by
    unfold Deposit.newTotal
    rw [ite_eq_left none_, amount, cash]
  unfold Deposit.Allowed Deposit.WellFormed Deposit.MarketTakesMoney Deposit.FirstUse IsMarketOf Attempt.Distinct
  rw [minted, total, receipt', market', receipt_, market_, pool]
  exact ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel,
      .inl ⟨by decide +kernel, .tail _ (.head _), by decide +kernel⟩,
      ⟨is, rfl, rfl, rfl, rfl, show insCoreProgKey ≠ insPid by decide⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
    by
      dsimp only
      decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by rw [none_, Nat.zero_div]; exact Nat.zero_le _⟩

theorem pay_accepted : pay.CoreAccepts := by
  refine ⟨?_, fun c₁ _ kept =>
    takes (show insCoreProgKey ≠ _ by decide) (show insCoreProgKey ≠ _ by decide) fun a listed => ?_⟩
  · intro a listed
    have plain (k : Pubkey) (member : k ∈ [insDexKey, insMktKey, source, vault]) :
        (make.committed.acctOrEmpty k).executable = false := by
      rw [same (by
        revert k
        decide) (by
        revert k
        decide)]
      revert k
      decide +kernel
    change a ∈ [insDexKey, insMktKey, source, vault].map make.committed.acctOrEmpty at listed
    obtain ⟨k, member, rfl⟩ := List.mem_map.mp listed
    exact plain k member
  · rw [(kept a.1).2]
    have passed : a.1 ∈ metas.map TxAccMeta.key := by
      change a ∈ [(insDexKey, true, false), (insMktKey, true, false), (owner, false, true),
        (source, true, false), (insMintKey, false, false), (vault, true, false),
        (splTokenProgId, false, false)] at listed
      revert a
      decide
    obtain ⟨m, member, is⟩ := List.mem_map.mp passed
    rw [← is]
    exact small m member

theorem someHistory : SomeHistory := by
  have ok : pay.ok := DepositPromises.works_if _ pay_allowed pay_accepted
  obtain ⟨_, made⟩ := step make rfl make_ok (by decide +kernel)
  obtain ⟨_, paid⟩ := step pay rfl ok (by decide +kernel)
  obtain ⟨_, _, _, poolIs⟩ := DepositPromises.pool_has_more pay ok
  obtain ⟨new, more, _, receiptIs⟩ := DepositPromises.receipt_has_more pay ok
  have pool : pay.committed.acctOrEmpty insNewPoolKey = pay.pool.new :=
    History.committed_of (k := insNewPoolKey) pay ok poolIs
  have receipt_ : pay.committed.acctOrEmpty receipt = pay.receipt.new :=
    History.committed_of (k := receipt) pay ok receiptIs
  refine ⟨dep, pay.committed, insNewPoolKey, receipt, ⟨rfl, by decide, world systemProgId, _, unowned,
    .entry given (.entry made (.entry paid (.nil _)))⟩, ?_, ?_, ?_, ?_⟩
  · unfold IsPool
    rw [pool]
    exact poolIs
  · unfold IsReceipt
    rw [receipt_]
    exact receiptIs
  · unfold receiptAt
    rw [receipt_]
    exact congrArg Receipt.pool new
  · unfold receiptAt
    rw [receipt_]
    intro zero
    have some_ : 0 < pay.minted := pay_allowed.2.2.1
    have none_ : pay.receipt.after.shares.toNat = 0 := congrArg UInt64.toNat zero
    change pay.receipt.after.shares.toNat = _ + pay.minted at more
    omega

theorem history_promises : HistoryPromises :=
  ⟨History.sharesAreCovered, History.myReceiptStaysMine, History.poolRulesStay, someHistory⟩

end Percolator.Insurance.Proofs.HistoryExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.HistoryExample."
