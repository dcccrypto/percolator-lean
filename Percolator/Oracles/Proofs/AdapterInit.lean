import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TransactionHandlerPdaWorks
import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TypedRecordLemmas
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Audit.AdapterInit

/-! Op 0 of the adapter: the promises of `Percolator.Oracles.Audit.AdapterInit`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterInit

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.FrameAuto
open Percolator.Oracles.Audit.AdapterInit

svm_record_theorems Percolator.Oracle.Rec.Adapter

/-! ### The handler -/

variable {n : Nat} {adp percProg mkt : Fin n} {read : Query (Fin n) 109 AdapterSetup}
  {signer : PdaSigner (Fin n)}

theorem safe : (initHandler adp percProg mkt read signer).toUpdateN.Safe := by
  refine (initHandler adp percProg mkt read signer).toVerifiedHandlerN.safe
    (tSpecs := fun _ => freshAdapter)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  have inside : ∀ r : Rec.Adapter, ((Rec.Adapter.init r).words.all
      fun f => decide (f.1.toNat + 8 ≤ Rec.Adapter.size.toNat)) = true := fun _ => rfl
  exact of_decide_eq_true (List.all_eq_true.mp (inside _) f hf)

theorem bounded (inside : ∀ x : Query.Inputs (Fin n), 109 ≤ x.ix.size →
      UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size → read.bounded x) :
    (initHandler adp percProg mkt read signer).toUpdateN.Bounded := by
  refine (initHandler adp percProg mkt read signer).toVerifiedHandlerN.bounded (fun p hp => ?_)
    (fun x long sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Adapter.size.toNat by decide⟩
    · exact ⟨trivial, show (0 : UInt64).toNat + 4 ≤ Percolator.Rec.Market.size.toNat by decide⟩
  · have size : UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize _ rfl
    exact inside x long size

theorem bind_inv {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Query.Inputs ι} {y : β}
    (h : (q >>= f).eval x = .ok y) : ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok y := by
  change (q.eval x >>= fun a => (f a).eval x) = .ok y at h
  cases e : q.eval x with
  | error => rw [e] at h; exact nomatch h
  | ok a => rw [e] at h; exact ⟨a, rfl, h⟩

theorem check_inv {ι : Type} {l : Nat} {b : Bool} {err : UInt64} {x : Query.Inputs ι} {u : Unit}
    (h : (Query.check (l := l) b err).eval x = .ok u) : b = true := by
  change (if b then Except.ok () else .error err) = .ok u at h
  cases b
  · exact nomatch h
  · rfl

/-- What the handler's checks say about its accounts `x`. -/
structure Checked {n : Nat} (x : Query.Inputs (Fin n)) (auth percProg mkt feed : Fin n) (hasQuote : Bool)
    (s : AdapterSetup) : Prop where
  length        : UInt64.ofNat x.ix.size = 109
  percProg      : s.percProg = x.key percProg
  market        : s.market = x.key mkt
  feedAccount   : s.feedAccount = x.key feed
  dex           : s.dex = byteArrayReadPubkey (x.acct mkt).data Percolator.Rec.Market.dexOff.toNat
  marketId      : s.marketId = byteArrayReadU64 (x.acct mkt).data Percolator.Rec.Market.marketIdOff.toNat
  feedOwner     : s.feedOwner = (x.acct feed).owner
  feedAlive     : (x.acct feed).lamports ≠ 0
  named         : byteArrayReadPubkey (x.acct mkt).data Percolator.Rec.Market.oracleAuthOff.toNat = x.key auth
  feedType      : s.feedType = byteArrayRead x.ix 2 ∧ s.feedType ≤ FEED_SWITCHBOARD
  quoteFeedType : s.quoteFeedType = byteArrayRead x.ix 3 ∧
                    if hasQuote then s.quoteFeedType ≤ FEED_SWITCHBOARD else s.quoteFeedType = 0
  maxFeedAge    : s.maxFeedAge = byteArrayReadU64 x.ix 4 ∧ 1 ≤ s.maxFeedAge ∧
                    s.maxFeedAge ≤ MAX_ORACLE_STALENESS
  maxConfBps    : s.maxConfBps = byteArrayReadU64 x.ix 12 ∧ s.maxConfBps ≤ BPS_DEN
  fundingBps    : s.fundingBps = byteArrayReadU64 x.ix 20 ∧ s.fundingBps ≤ BPS_DEN
  feedId        : s.feedId = byteArrayReadPubkey x.ix 28
  pinned        : s.feedType = FEED_PYTH_V2 → nonZero s.feedId = true
  quotePinned   : s.quoteFeedType = FEED_PYTH_V2 → nonZero s.quoteFeedId = true
  hybrid        : byteArrayRead x.ix 92 ≤ 1
  alpha         : s.alpha = byteArrayReadU64 x.ix 93 ∧ s.alpha ≤ BPS_DEN
  maxDev        : s.maxDev = byteArrayReadU64 x.ix 101 ∧ s.maxDev ≤ BPS_DEN
  noAverage     : s.alpha = 0 → byteArrayRead x.ix 92 = 0 → s.maxDev = 0
  flags         : s.flags = (if hasQuote then FLAG_HAS_QUOTE else 0) |||
                    (if nonZero s.feedId then FLAG_PIN_FID else 0) |||
                    (if nonZero s.quoteFeedId then FLAG_PIN_QFID else 0) |||
                    (if byteArrayRead x.ix 92 != 0 then FLAG_HYBRID_AH else 0)

theorem setup_ok {auth percProg mkt feed : Fin n} {hasQuote : Bool} {quote : Query (Fin n) 109 QuotePins}
    {x : Query.Inputs (Fin n)} {s : AdapterSetup}
    (h : (adapterSetup auth percProg mkt feed hasQuote quote).eval x = .ok s) :
    ∃ q, quote.eval x = .ok q ∧ Checked x auth percProg mkt feed hasQuote s ∧
      s.quoteFeed = q.account ∧ s.quoteFeedOwner = q.owner ∧ s.quoteFeedId = q.id := by
  unfold adapterSetup at h
  obtain ⟨len, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLen := check_inv h1
  obtain ⟨lam, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLive := check_inv h1
  obtain ⟨same, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cNamed := check_inv h1
  obtain ⟨ft, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨qft, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨age, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨conf, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨fund, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cFt := check_inv h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cQft := check_inv h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLim := check_inv h1
  obtain ⟨fid, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cPyth := check_inv h1
  obtain ⟨hyb, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨alpha, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨dev, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cAvg := check_inv h1
  obtain ⟨q, hq, h⟩ := bind_inv h
  obtain ⟨_, h1, h⟩ := bind_inv h; have cQuotePyth := check_inv h1
  obtain ⟨k1, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k2, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k3, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨dex, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨number, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k4, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  cases Except.ok.inj h
  refine ⟨q, hq, ?_, rfl, rfl, rfl⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ge_iff_le,
    gt_iff_lt] at cLen cLive cNamed cFt cLim cAvg cPyth cQuotePyth
  obtain ⟨⟨⟨age1, age2⟩, conf1⟩, fund1⟩ := cLim
  obtain ⟨⟨⟨hyb1, alpha1⟩, dev1⟩, avg⟩ := cAvg
  refine { length := cLen, percProg := rfl, market := rfl, feedAccount := rfl, dex := rfl, marketId := rfl,
           feedOwner := rfl, feedAlive := cLive, named := cNamed, feedType := ⟨rfl, cFt⟩,
           quoteFeedType := ⟨rfl, ?_⟩, maxFeedAge := ⟨rfl, age1, age2⟩, maxConfBps := ⟨rfl, conf1⟩,
           fundingBps := ⟨rfl, fund1⟩, feedId := rfl, pinned := fun t => cPyth.resolve_left fun n => n t,
           quotePinned := fun t => cQuotePyth.resolve_left fun n => n t, hybrid := hyb1, alpha := ⟨rfl, alpha1⟩,
           maxDev := ⟨rfl, dev1⟩, noAverage := ?_, flags := rfl }
  · cases hasQuote
    · simpa using cQft
    · simpa using cQft
  · intro a0 h0
    change byteArrayReadU64 x.ix (93 : UInt64).toNat = 0 at a0
    rcases avg with (pos | hy) | zero
    · rw [a0] at pos; exact absurd pos (by decide)
    · exact absurd h0 hy
    · exact zero

/-- The read stays inside the accounts and the data. -/
theorem setup_bounded {auth percProg mkt feed : Fin n} {hasQuote : Bool} {quote : Query (Fin n) 109 QuotePins}
    (inside : ∀ x : Query.Inputs (Fin n), 109 ≤ x.ix.size → quote.bounded x) (x : Query.Inputs (Fin n))
    (long : 109 ≤ x.ix.size) (size : UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size) :
    (adapterSetup auth percProg mkt feed hasQuote quote).bounded x := by
  unfold adapterSetup readDex
  repeat' first
    | exact trivial
    | exact inside x long
    | apply And.intro
    | intro _ _
  all_goals first
    | exact Nat.le_trans (show _ ≤ 109 by decide) long
    | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct mkt).data.size).toNat
       rw [size]
       decide)

theorem pins_bounded {quote : Fin n} (x : Query.Inputs (Fin n)) : (quotePins quote).bounded x := by
  unfold quotePins
  repeat' first
    | exact trivial
    | apply And.intro
    | intro _ _

theorem pins_ok {quote : Fin n} {x : Query.Inputs (Fin n)} {q : QuotePins}
    (h : (quotePins quote).eval x = .ok q) :
    (x.acct quote).lamports ≠ 0 ∧ q.account = x.key quote ∧ q.owner = (x.acct quote).owner ∧
      q.id = byteArrayReadPubkey x.ix 60 := by
  unfold quotePins at h
  obtain ⟨lam, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have live := check_inv h1
  obtain ⟨k1, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k2, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k3, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  cases Except.ok.inj h
  exact ⟨by simpa using live, rfl, rfl, rfl⟩

/-! ### How the program reaches the two handlers -/

theorem plain_eq : initAdapterPlain =
    CheckedDispatch.exactly 5 (Handler.entryPda plainAuthority initPlain) := by
  have body : (fun input => unroll_entry (Handler.entryPda plainAuthority initPlain (input := input))) =
      fun input => Handler.entryPda plainAuthority initPlain (input := input) :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  funext input
  unfold initAdapterPlain
  rw [body]

theorem quote_eq : initAdapterQuote =
    CheckedDispatch.exactly 6 (Handler.entryPda quoteAuthority initQuote) := by
  have body : (fun input => unroll_entry (Handler.entryPda quoteAuthority initQuote (input := input))) =
      fun input => Handler.entryPda quoteAuthority initQuote (input := input) :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  funext input
  unfold initAdapterQuote
  rw [body]

theorem routed : Attempt.Routes Adapter.dispatch 0 Adapter.init := by
  intro c ms sg ix pid st bounds same nonEmpty op
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 0 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [op] at h
    exact (congrFun same _).trans h
  unfold Adapter.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

/-- `Init` chooses by the second byte: whether there is a quote feed. -/
theorem init_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem) :
    Adapter.init ACC_MEM_LO st =
      if 2 ≤ ix.size then
        CheckedDispatch.selectOp [((0 : UInt8), initAdapterPlain), (1, initAdapterQuote)]
          Err.invalidInstructionData (byteArrayRead ix 1) ACC_MEM_LO st
      else .err Err.invalidInstructionData st := by
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have size : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  unfold Adapter.init
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  by_cases long : 2 ≤ ix.size
  · have le : UInt64.ofNat ix.size ≥ 2 := UInt64.le_iff_toNat_le.mpr (by rw [size]; exact long)
    have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 := by
      have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 1) = byteArrayRead ix 1 :=
        TxBuilderAuto.readIxByte b 1 long
      exact (congrFun same _).trans h
    simp only [ite_eq_left long, SolanaM.require, decide_eq_true le, ↓reduceIte, Bind.bind, SolanaM.bind,
      SolanaM.pure, loadU8, rawLoadU8]
    rw [byte]
    rfl
  · have le : ¬ UInt64.ofNat ix.size ≥ 2 := fun h => long (by
      have := UInt64.le_iff_toNat_le.mp h
      rwa [size] at this)
    simp only [ite_eq_right long, SolanaM.require, decide_eq_false le, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, SolanaM.bind, SolanaM.fail]

/-! ### What a successful Init checked and wrote -/

theorem nonZero_iff (k : Pubkey) : nonZero k = true ↔ k ≠ default := by
  obtain ⟨a, b, c, e⟩ := k
  have d : (default : Pubkey) = ⟨0, 0, 0, 0⟩ := rfl
  rw [d]
  simp only [nonZero, bne_iff_ne, ne_eq, UInt64.or_eq_zero_iff, Pubkey.mk.injEq, and_assoc]

/-- The quote side, as the handler read it and as the call shows it. -/
def QuoteSide (d : Init) (s : AdapterSetup) : Prop :=
  if d.args.hasQuote = 1 then
    ∃ q, d.quote = some q ∧ q.old.lamports ≠ 0 ∧ s.quoteFeed = q.key ∧ s.quoteFeedOwner = q.old.owner ∧
      s.quoteFeedId = byteArrayReadPubkey d.ix 60
  else s.quoteFeed = default ∧ s.quoteFeedOwner = default ∧ s.quoteFeedId = default

/-- Everything a successful Init established, for either number of accounts. -/
structure Ran (d : Init) (s : AdapterSetup) (bump : UInt8) : Prop where
  allowed : d.Allowed
  canonical : CanonicalBump (seeds d.adapter.key) d.pid d.authority.key bump
  record : newAdapter s bump = d.record bump
  wrote : Wrote d.c d.committed d.pid [(d.adapter.key, (Rec.Adapter.init (newAdapter s bump)).words)]
  calls : d.calls = []

theorem record_eq (d : Init) (s : AdapterSetup) (bump : UInt8) (hasQuote : Bool)
    (which : hasQuote = decide (d.args.hasQuote = 1))
    (checked : Checked d.inputs 1 2 3 4 hasQuote s) (side : QuoteSide d s) :
    newAdapter s bump = d.record bump := by
  have data : d.inputs.ix = d.ix := rfl
  have flags : s.flags = flagsOf d.args := by
    rw [checked.flags, data]
    unfold flagsOf
    have feed : nonZero s.feedId = true ↔ d.args.feedId ≠ default := by
      rw [checked.feedId, data]
      exact nonZero_iff _
    have quote : nonZero s.quoteFeedId = true ↔ d.args.hasQuote = 1 ∧ d.args.quoteFeedId ≠ default := by
      unfold QuoteSide at side
      split at side
      · rename_i h
        obtain ⟨_, _, _, _, _, id⟩ := side
        rw [id, nonZero_iff]
        exact ⟨fun n => ⟨h, n⟩, fun n => n.2⟩
      · rename_i h
        rw [side.2.2, nonZero_iff]
        exact ⟨fun n => absurd rfl n, fun n => absurd n.1 h⟩
    have q : (hasQuote = true) = (d.args.hasQuote = 1) := by rw [which, decide_eq_true_eq]
    have hyb : (byteArrayRead d.ix 92 != 0) = true ↔ d.args.hybrid ≠ 0 := bne_iff_ne
    simp only [q, feed, quote, hyb]
  have quoteFields : s.quoteFeed = (d.quote.map (·.key)).getD default ∧
      s.quoteFeedOwner = (d.quote.map (·.old.owner)).getD default ∧
      s.quoteFeedId = if d.args.hasQuote = 1 then d.args.quoteFeedId else default := by
    unfold QuoteSide at side
    split at side
    · rename_i h
      obtain ⟨q, have_, _, a, b, c⟩ := side
      rw [have_, ite_eq_left h]
      exact ⟨a, b, c⟩
    · rename_i h
      have none_ : d.quote = none := by unfold Init.quote; rw [ite_eq_right h]
      rw [none_, ite_eq_right h]
      exact side
  unfold newAdapter Init.record
  simp only [flags, quoteFields.1, quoteFields.2.1, quoteFields.2.2, checked.percProg,
    checked.market, checked.dex, checked.marketId, checked.feedAccount, checked.feedOwner, checked.feedType.1,
    checked.quoteFeedType.1,
    checked.maxFeedAge.1, checked.maxConfBps.1, checked.fundingBps.1, checked.feedId, checked.alpha.1,
    checked.maxDev.1]
  rfl

/-- The two handlers, given what they checked. -/
theorem allowed_of (d : Init) (s : AdapterSetup) (hasQuote : Bool)
    (which : hasQuote = decide (d.args.hasQuote = 1)) (byte : d.args.hasQuote ≤ 1)
    (count : d.metas.length = 5 + (if d.args.hasQuote = 1 then 1 else 0)) (distinct : d.Distinct)
    (checked : Checked d.inputs 1 2 3 4 hasQuote s) (side : QuoteSide d s)
    (signed : d.adapter.signed ∧ d.adapter.writable)
    (fresh : IsRecord d.adapter.old d.pid Percolator.Oracle.Rec.Adapter.size 0)
    (market : IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.MAGIC_MARKET)
    (authority : AtCanonical (seeds d.adapter.key) d.pid d.authority.key) : d.Allowed := by
  have data : d.inputs.ix = d.ix := rfl
  have q : (hasQuote = true) = (d.args.hasQuote = 1) := by rw [which, decide_eq_true_eq]
  have len : d.ix.size = 109 := by
    have h := congrArg UInt64.toNat checked.length
    rw [data] at h
    exact (CommitCoverage.fullBundle (progId := d.pid) d.fits).ixSlice_len_toNat.symm.trans h
  refine
    { accounts := ⟨count, distinct⟩, length := len, signed, fresh, authority, market,
      named := checked.named, feed := checked.feedAlive, args := ?_, quote := ?_ }
  · refine
      { quoteByte := byte, feed := ?_, quoteFeed := ?_, age := ?_, conf := ?_, funding := ?_,
        hybridByte := checked.hybrid, alpha := ?_, deviation := ?_, pinned := ?_, quotePinned := ?_,
        noAverage := ?_ }
    · have h := checked.feedType
      rw [show d.args.feedType = s.feedType from h.1.symm]
      exact h.2
    · have h := checked.quoteFeedType
      simp only [q] at h
      rw [show d.args.quoteFeedType = s.quoteFeedType from h.1.symm]
      exact h.2
    · have h := checked.maxFeedAge
      rw [show d.args.maxFeedAge = s.maxFeedAge from h.1.symm]
      exact h.2
    · have h := checked.maxConfBps
      rw [show d.args.maxConfBps = s.maxConfBps from h.1.symm]
      exact h.2
    · have h := checked.fundingBps
      rw [show d.args.fundingBps = s.fundingBps from h.1.symm]
      exact h.2
    · have h := checked.alpha
      rw [show d.args.alphaBps = s.alpha from h.1.symm]
      exact h.2
    · have h := checked.maxDev
      rw [show d.args.maxDevBps = s.maxDev from h.1.symm]
      exact h.2
    · intro t
      have h := checked.pinned (checked.feedType.1.trans t)
      rw [checked.feedId, data] at h
      exact (nonZero_iff _).mp h
    · intro quoted t
      have h := checked.quotePinned (checked.quoteFeedType.1.trans t)
      unfold QuoteSide at side
      rw [ite_eq_left quoted] at side
      obtain ⟨_, _, _, _, _, id⟩ := side
      rw [id] at h
      exact (nonZero_iff _).mp h
    · intro a0 h0
      have h := checked.noAverage
      rw [checked.alpha.1, checked.maxDev.1] at h
      exact h a0 h0
  · intro h
    unfold QuoteSide at side
    rw [ite_eq_left h] at side
    obtain ⟨x, have_, live, _⟩ := side
    exact ⟨x, have_, live⟩

theorem canonical_of {m : Nat} (d : Init) (check : PdaCheck (Fin m)) (x : Query.Inputs (Fin m))
    (flat : check.flatBytes x = seeds d.adapter.key) (prog : check.prog.get x = d.pid)
    (acct : x.key check.account = d.authority.key) (address : check.matchesPda x = true) :
    CanonicalBump (seeds d.adapter.key) d.pid d.authority.key (check.bump x) := by
  have found := (check.matchesPda_iff x).mp address
  unfold PdaSeeds.canonical at found
  rw [flat, prog, acct] at found
  exact found

theorem size_of_exact (d : Init) (i : Nat) (listed : i < d.metas.length) {w : UInt64}
    (exact_ : UInt64.ofNat (d.c.acctOrEmpty (d.metas[i]).key).data.size = w) :
    (d.c.acctOrEmpty (d.metas[i]).key).data.size = w.toNat := by
  have small : (d.c.acctOrEmpty (d.metas[i]).key).data.size < 2 ^ 64 := by
    have bound := d.fits.2.1 (d.metas[i]) (List.getElem_mem _)
    change (d.c.acctOrEmpty (d.metas[i]).key).data.size < _
    omega
  rw [← exact_, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem nodup_of (metas : List TxAccMeta) {m : Nat} (count : metas.length = m)
    (apart : ∀ i j : Fin m, i ≠ j →
      (metas[i.val]'(count ▸ i.isLt)).key ≠ (metas[j.val]'(count ▸ j.isLt)).key) :
    (metas.map (·.key)).Nodup := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj less same => ?_
  rw [List.length_map] at hi hj
  refine apart ⟨i, count ▸ hi⟩ ⟨j, count ▸ hj⟩ (fun e => Nat.ne_of_lt less (Fin.mk.inj e)) ?_
  rw [List.getElem_map, List.getElem_map] at same
  exact same

/-- One of the two handlers succeeded: what follows. -/
theorem of_handler {m : Nat} (d : Init) (check : PdaGate (Fin m))
    (h : PdaSigner (Fin m) → UInt64 → Handler 1 (Fin m) 109 AdapterSetup Unit)
    {dupErr : UInt64} {owned : check.seeds.prog = .program}
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ signer v new p, (h signer d.c.slot).after v d.c.slot new p = Pure.pure ())
    (ran : RanCalling (CheckedDispatch.exactly m (Handler.entryPda check h dupErr owned))
      d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (fits : m < 2 ^ 64) :
    ∃ count : d.metas.length = m,
      let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex m (Nat.le_of_eq count.symm)) m
      let g := h (check.signer x) d.c.slot
      ∃ s, Saw x d.c d.metas d.sg d.ix d.pid ∧ check.matchesPda x = true ∧ (∀ p ∈ g.specs, p.2.Sat x p.1) ∧
        g.read.eval x = .ok s ∧ d.Distinct ∧ d.calls = [] ∧
        Wrote d.c d.committed d.pid (List.ofFn fun i => (x.key (g.targets i), (g.fields i s d.c.slot ()).words)) := by
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits ran fits
  obtain ⟨_, v, _, b, _, _, _, _, _, read', _, _, slots, _⟩ := Handler.ran_pda h safe bound d.fits ran fits
  obtain ⟨_, s, _, saw, address, sat, read, _, _, noCalls, wrote⟩ :=
    Handler.ran_pda_no_call h safe bound quiet d.fits ran fits
  refine ⟨count, s, saw, address, sat, read, ?_, noCalls, wrote⟩
  refine nodup_of d.metas count fun i j ne same => ne ?_
  have ni := (slots i).1
  have nj := (slots j).1
  exact Fin.ext (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex m (Nat.le_of_eq count.symm) i).isLt
    (prefixIndex m (Nat.le_of_eq count.symm) j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) same)

/-- What the two account specs say. -/
structure Accounts {n : Nat} (x : Query.Inputs (Fin n)) (adp percProg mkt : Fin n) : Prop where
  signed : x.signer adp = true
  writable : x.writable adp = true
  owned : (x.acct adp).owner = x.pid
  live : (x.acct adp).lamports ≠ 0
  size : UInt64.ofNat (x.acct adp).data.size = Rec.Adapter.size
  tag : byteArrayReadU32 (x.acct adp).data 0 = 0
  marketOwner : (x.acct mkt).owner = x.key percProg
  marketLive : (x.acct mkt).lamports ≠ 0
  marketSize : UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size
  marketTag : byteArrayReadU32 (x.acct mkt).data (0 : UInt64).toNat = MAGIC_MARKET

theorem accounts_of {n : Nat} {x : Query.Inputs (Fin n)} {adp percProg mkt : Fin n}
    {read : Query (Fin n) 109 AdapterSetup} {signer : PdaSigner (Fin n)}
    (sat : ∀ p ∈ (initHandler adp percProg mkt read signer).specs, p.2.Sat x p.1) :
    Accounts x adp percProg mkt := by
  have a : (freshAdapter (ι := Fin n)).Sat x adp := sat _ (List.Mem.head _)
  have m := sat _ (List.Mem.tail _ (List.Mem.head _))
  have live : (x.acct adp).lamports ≠ 0 := a.lamports (by rfl)
  have marketLive : (x.acct mkt).lamports ≠ 0 := m.lamports (by rfl)
  exact ⟨a.signer rfl, a.writable rfl, a.owner, live,
    (a.exactSize Rec.Adapter.size rfl).trans (by decide), a.tag 0 0 rfl, m.owner, marketLive,
    m.exactSize Percolator.Rec.Market.size rfl, m.tag (0 : UInt64) MAGIC_MARKET rfl⟩

theorem plainSafe {slot : UInt64} (signer : PdaSigner (Fin 5)) : (initPlain signer slot).toUpdateN.Safe :=
  safe

theorem quoteSafe {slot : UInt64} (signer : PdaSigner (Fin 6)) : (initQuote signer slot).toUpdateN.Safe :=
  safe

theorem plainBounded {slot : UInt64} (signer : PdaSigner (Fin 5)) : (initPlain signer slot).toUpdateN.Bounded :=
  bounded fun x long size => setup_bounded (fun _ _ => trivial) x long size

theorem quoteBounded {slot : UInt64} (signer : PdaSigner (Fin 6)) : (initQuote signer slot).toUpdateN.Bounded :=
  bounded fun x long size => setup_bounded (fun x _ => pins_bounded x) x long size

/-- The handler that the second byte chooses ran. -/
theorem chosen (d : Init) (ok : d.ok) :
    (d.args.hasQuote = 0 ∧ RanCalling initAdapterPlain d.c d.metas d.sg d.ix d.pid d.committed d.calls) ∨
    (d.args.hasQuote = 1 ∧ RanCalling initAdapterQuote d.c d.metas d.sg d.ix d.pid d.committed d.calls) := by
  obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done,
    after, recorded⟩ := d.ran_routed routed ok
  rw [init_run d.fits same] at done
  split at done
  rotate_left
  · exact nomatch done
  simp only [CheckedDispatch.selectOp] at done
  split at done
  · rename_i byte
    exact .inl ⟨show byteArrayRead d.ix 1 = 0 by simpa using byte, st, post, same, stack, now, time, none_, caller,
        privileges, lens, rent,
      policy, unlinked, done, after, recorded⟩
  split at done
  · rename_i byte
    exact .inr ⟨show byteArrayRead d.ix 1 = 1 by simpa using byte, st, post, same, stack, now, time, none_, caller,
        privileges, lens, rent,
      policy, unlinked, done, after, recorded⟩
  · exact nomatch done

theorem ran (d : Init) (ok : d.ok) : ∃ s bump, Ran d s bump := by
  rcases chosen d ok with ⟨byte, run⟩ | ⟨byte, run⟩
  · rw [plain_eq] at run
    have which : false = decide (d.args.hasQuote = 1) := by rw [byte]; rfl
    obtain ⟨count, s, saw, address, sat, read, distinct, calls, wrote⟩ :=
      of_handler d plainAuthority.gate initPlain plainSafe plainBounded (fun _ _ _ _ => rfl) run (by decide)
    obtain ⟨q, hq, checked, a, b, c⟩ := setup_ok read
    cases Except.ok.inj hq
    have checked' : Checked d.inputs 1 2 3 4 false s := { checked with }
    have side : QuoteSide d s := by
      unfold QuoteSide
      rw [byte]
      exact ⟨a, b, c⟩
    have acc := accounts_of sat
    have found := canonical_of d plainAuthority _ (by
      simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, plainAuthority, Query.Key.get, List.append_nil, seeds]
      rfl) saw.program rfl address
    refine ⟨s, _, ?_, found, record_eq d s _ false which checked' side, wrote, calls⟩
    refine allowed_of d s false which (by rw [byte]; decide) (by rw [byte]; exact count) distinct checked' side
      ⟨?_, ?_⟩ ?_ ?_ ⟨_, found⟩
    · change d.adapter.key ∈ d.sg
      exact of_decide_eq_true ((saw.signer 0).symm.trans acc.signed)
    · exact (saw.writable 0).symm.trans acc.writable
    · exact ⟨acc.live, acc.owned.trans saw.program, size_of_exact d 0 (by omega) acc.size, acc.tag⟩
    · exact ⟨acc.marketLive, acc.marketOwner, size_of_exact d 3 (by omega) acc.marketSize, acc.marketTag⟩
  · rw [quote_eq] at run
    have which : true = decide (d.args.hasQuote = 1) := by rw [byte]; rfl
    obtain ⟨count, s, saw, address, sat, read, distinct, calls, wrote⟩ :=
      of_handler d quoteAuthority.gate initQuote quoteSafe quoteBounded (fun _ _ _ _ => rfl) run (by decide)
    obtain ⟨q, hq, checked, a, b, c⟩ := setup_ok read
    obtain ⟨live, ka, ko, ki⟩ := pins_ok hq
    have checked' : Checked d.inputs 1 2 3 4 true s := { checked with }
    have side : QuoteSide d s := by
      unfold QuoteSide
      rw [byte, ite_eq_left rfl]
      have len : 5 < d.metas.length := by omega
      refine ⟨d.accountAt d.metas[5] id, ?_, live, a.trans ka, b.trans ko, c.trans ki⟩
      unfold Init.quote Attempt.passed
      rw [byte, ite_eq_left rfl, List.drop_eq_getElem_cons len]
      rfl
    have acc := accounts_of sat
    have found := canonical_of d quoteAuthority _ (by
      simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, quoteAuthority, Query.Key.get, List.append_nil, seeds]
      rfl) saw.program rfl address
    refine ⟨s, _, ?_, found, record_eq d s _ true which checked' side, wrote, calls⟩
    refine allowed_of d s true which (by rw [byte]; decide) (by rw [byte]; exact count) distinct checked' side
      ⟨?_, ?_⟩ ?_ ?_ ⟨_, found⟩
    · change d.adapter.key ∈ d.sg
      exact of_decide_eq_true ((saw.signer 0).symm.trans acc.signed)
    · exact (saw.writable 0).symm.trans acc.writable
    · exact ⟨acc.live, acc.owned.trans saw.program, size_of_exact d 0 (by omega) acc.size, acc.tag⟩
    · exact ⟨acc.marketLive, acc.marketOwner, size_of_exact d 3 (by omega) acc.marketSize, acc.marketTag⟩

/-! ### The promises -/

theorem onlyIf : OnlyIf := fun d ok =>
  have ⟨_, _, r⟩ := ran d ok
  r.allowed

theorem effect : Effect := by
  intro d ok
  obtain ⟨s, bump, r⟩ := ran d ok
  have fresh := r.allowed.fresh
  obtain ⟨found, has⟩ : ∃ found, d.c.accts d.adapter.key = some found := by
    cases h : d.c.accts d.adapter.key with
    | some found => exact ⟨found, rfl⟩
    | none =>
      have live : (d.c.acctOrEmpty d.adapter.key).lamports ≠ 0 := fresh.1
      simp only [Chain.acctOrEmpty, h] at live
      exact absurd rfl live
  have old : d.adapter.old = found := by
    change d.c.acctOrEmpty d.adapter.key = found
    simp [Chain.acctOrEmpty, has]
  rw [old] at fresh
  have new := r.wrote.written _ (List.mem_singleton.mpr rfl) found has
  have committed : d.adapter.committed =
      { found with data := afterWrites found (Rec.Adapter.init (newAdapter s bump)).words } := by
    change d.committed.acctOrEmpty d.adapter.key = _
    simp only [Chain.acctOrEmpty, new]
  have now : d.adapter.new = d.adapter.committed := by
    change d.after.acctOrEmpty d.adapter.key = d.committed.acctOrEmpty d.adapter.key
    have run : d.after = LeanSVM.Verify.removeEmptied d.c d.committed := by
      obtain ⟨post, run⟩ := ok
      unfold Attempt.after
      rw [run]
    have live : found.lamports ≠ 0 := fresh.1
    have was : d.c.acctOrEmpty d.adapter.key = found := old
    rw [run]
    simp only [Chain.acctOrEmpty, LeanSVM.Verify.removeEmptied, new, has, live, false_and, ↓reduceIte]
  have fit : Rec.Adapter.size.toNat ≤ found.data.size := by
    rw [show found.data.size = Rec.Adapter.size.toNat from fresh.2.2.1]
    exact Nat.le_refl _
  refine ⟨⟨bump, r.canonical, ?_⟩, ?_, ?_, fun k out => r.wrote.others k (by simpa using out), r.calls⟩
  · change Rec.Adapter.readBytes d.adapter.new.data = d.record bump
    rw [now, committed, ← r.record, TypedRecord.afterWrites_eq]
    exact Rec.Adapter.readBytes_init _ _ fit
  · rw [now, committed, TypedRecord.afterWrites_eq]
    exact Rec.Adapter.init_marker _ _ fit
  · refine ⟨by rw [old]; exact fresh.1, ?_, ?_⟩
    · rw [now, committed, old]
    · rw [now, committed, old, TypedRecord.afterWrites_eq]
      exact DslLifecycle.applyWordsBytes_size _ _

/-! ### An allowed Init succeeds -/

theorem bind_run {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Query.Inputs ι} {a : α}
    {r : Except UInt64 β} (first : q.eval x = .ok a) (then_ : (f a).eval x = r) : (q >>= f).eval x = r := by
  change (q.eval x >>= fun a => (f a).eval x) = r
  rw [first]
  exact then_

theorem check_run {ι : Type} {l : Nat} {b : Bool} {err : UInt64} {x : Query.Inputs ι} (yes : b = true) :
    (Query.check (l := l) b err).eval x = .ok () := by
  change (if b then Except.ok () else .error err) = .ok ()
  rw [yes]
  rfl

/-- The checks of the handler pass on allowed arguments. -/
theorem setup_run {n : Nat} {auth percProg mkt feed : Fin n} {hasQuote : Bool} {quote : Query (Fin n) 109 QuotePins}
    {x : Query.Inputs (Fin n)} {q : QuotePins} (a : Args) (args : a.Allowed) (argsAre : a = argsOf x.ix)
    (side : hasQuote = decide (a.hasQuote = 1)) (length : UInt64.ofNat x.ix.size = 109)
    (live : (x.acct feed).lamports ≠ 0)
    (named : byteArrayReadPubkey (x.acct mkt).data Percolator.Rec.Market.oracleAuthOff.toNat = x.key auth)
    (quoted : quote.eval x = .ok q) (qpin : (a.quoteFeedType != FEED_PYTH_V2 || nonZero q.id) = true) :
    ∃ s, (adapterSetup auth percProg mkt feed hasQuote quote).eval x = .ok s := by
  subst argsAre
  have c1 : (UInt64.ofNat x.ix.size == 109) = true := by rw [length]; rfl
  have c2 : ((x.acct feed).lamports != 0) = true := bne_iff_ne.mpr live
  have c3 : (decide ((argsOf x.ix).feedType ≤ FEED_SWITCHBOARD)) = true := decide_eq_true args.feed
  have c4 : (if hasQuote then decide ((argsOf x.ix).quoteFeedType ≤ FEED_SWITCHBOARD)
      else (argsOf x.ix).quoteFeedType == 0) = true := by
    have h := args.quoteFeed
    rw [side]
    by_cases c : (argsOf x.ix).hasQuote = 1
    · rw [ite_eq_left c] at h
      rw [decide_eq_true c, ite_eq_left rfl]
      exact decide_eq_true h
    · rw [ite_eq_right c] at h
      rw [decide_eq_false c, ite_eq_right Bool.false_ne_true]
      exact beq_iff_eq.mpr h
  apply Exists.intro
  unfold adapterSetup
  apply bind_run; rfl
  apply bind_run; exact check_run c1
  apply bind_run; rfl
  apply bind_run; exact check_run c2
  apply bind_run; rfl
  apply bind_run; exact check_run (by exact decide_eq_true named)
  iterate 5 (apply bind_run; rfl)
  apply bind_run; exact check_run c3
  apply bind_run; exact check_run c4
  apply bind_run
  · refine check_run ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    exact ⟨⟨args.age, args.conf⟩, args.funding⟩
  apply bind_run; rfl
  have c5 : ((argsOf x.ix).feedType != FEED_PYTH_V2 || nonZero (argsOf x.ix).feedId) = true := by
    by_cases t : (argsOf x.ix).feedType = FEED_PYTH_V2
    · rw [(nonZero_iff _).mpr (args.pinned t), Bool.or_true]
    · rw [bne_iff_ne.mpr t, Bool.true_or]
  apply bind_run; exact check_run c5
  iterate 3 (apply bind_run; rfl)
  apply bind_run
  · refine check_run ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, gt_iff_lt]
    refine ⟨⟨⟨args.hybridByte, args.alpha⟩, args.deviation⟩, ?_⟩
    by_cases z : (argsOf x.ix).alphaBps = 0
    · by_cases y : (argsOf x.ix).hybrid = 0
      · exact .inr (args.noAverage z y)
      · exact .inl (.inr y)
    · refine .inl (.inl (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun e => z ?_)))
      exact UInt64.toNat_inj.mp e
  apply bind_run; exact quoted
  apply bind_run; exact check_run qpin
  exact rfl

/-- The handler behind its address check accepts, so `Init` succeeds. -/
theorem works_of {m : Nat} (d : Init) (check : PdaGate (Fin m))
    (h : PdaSigner (Fin m) → UInt64 → Handler 1 (Fin m) 109 AdapterSetup Unit) {dupErr : UInt64}
    {owned : check.seeds.prog = .program}
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ signer v new p, (h signer d.c.slot).after v d.c.slot new p = Pure.pure ())
    (start : Adapter.dispatch ACC_MEM_LO d.start =
      CheckedDispatch.exactly m (Handler.entryPda check h dupErr owned) Err.invalidArgument ACC_MEM_LO d.start)
    (count : d.metas.length = m) (distinct : d.Distinct) (long : 109 ≤ d.ix.size) (fits : m < 2 ^ 64) :
    let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex m (Nat.le_of_eq count.symm)) m
    let g := h (check.signer x) d.c.slot
    ∀ {v : AdapterSetup}, check.bounded x → check.matchesPda x = true → (∀ p ∈ g.specs, p.2.Sat x p.1) →
      (∀ p ∈ g.distinct, x.key p.1 ≠ x.key p.2) → g.read.eval x = .ok v →
      (g.compute v d.c.slot).eval = .ok () → d.ok := by
  intro x g v bounded pda sat apart read computed
  have prefixUnique : ((d.metas.take m).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entryPda check h dupErr owned, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  obtain ⟨_, _, _, post, run, _⟩ := Handler.works_pda_no_call h (dupErr := dupErr) (owned := owned) safe bound quiet dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy
    d.unlinked rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits (Nat.le_of_eq count.symm) prefixUnique long
    bounded pda sat apart read computed
  refine ⟨post, ?_⟩
  rw [start, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

theorem start_eq (d : Init) (long : 2 ≤ d.ix.size) :
    Adapter.dispatch ACC_MEM_LO d.start =
      CheckedDispatch.selectOp [((0 : UInt8), initAdapterPlain), (1, initAdapterQuote)]
        Err.invalidInstructionData (byteArrayRead d.ix 1) ACC_MEM_LO d.start := by
  rw [routed _ _ _ _ _ d.start d.fits rfl d.opcode.1 d.opcode.2, init_run (st := d.start) d.fits rfl, ite_eq_left long]

theorem old_adapter (d : Init) (h : 0 < d.metas.length) :
    d.adapter.old = d.c.acctOrEmpty (d.metas[0]).key ∧ d.adapter.key = (d.metas[0]).key := by
  exact ⟨rfl, rfl⟩

theorem old_market (d : Init) (h : 3 < d.metas.length) :
    d.market.old = d.c.acctOrEmpty (d.metas[3]).key ∧
        d.market.before = Percolator.Rec.Market.readBytes (d.c.acctOrEmpty (d.metas[3]).key).data := by
  exact ⟨rfl, rfl⟩

theorem old_feed (d : Init) (h : 4 < d.metas.length) : d.feed.old = d.c.acctOrEmpty (d.metas[4]).key := by
  rfl

theorem pins_run {n : Nat} {quote : Fin n} {x : Query.Inputs (Fin n)} (live : (x.acct quote).lamports ≠ 0) :
    ∃ q, (quotePins quote).eval x = .ok q ∧ q.id = byteArrayReadPubkey x.ix 60 := by
  suffices h : ∃ q, (quotePins quote).eval x = .ok q by
    obtain ⟨q, h⟩ := h
    exact ⟨q, h, (pins_ok h).2.2.2⟩
  apply Exists.intro
  unfold quotePins
  apply bind_run; rfl
  apply bind_run; exact check_run (bne_iff_ne.mpr live)
  iterate 3 (apply bind_run; rfl)
  exact rfl

theorem works : Works := by
  intro d a
  have count := a.accounts.1
  have long : 2 ≤ d.ix.size := by rw [a.length]; decide
  have long' : 109 ≤ d.ix.size := by rw [a.length]; exact Nat.le_refl _
  have size : UInt64.ofNat d.ix.size = 109 := by rw [a.length]; rfl
  have h0 : 0 < d.metas.length := by omega
  have h3 : 3 < d.metas.length := by omega
  have h4 : 4 < d.metas.length := by omega
  have fresh := a.fresh
  rw [(old_adapter d h0).1] at fresh
  have market := a.market
  rw [(old_market d h3).1] at market
  have named := a.named
  rw [(old_market d h3).2] at named
  have feed := a.feed
  rw [old_feed d h4] at feed
  have authority := a.authority
  have signed := a.signed
  obtain ⟨bump, found⟩ := authority
  have byte := a.args.quoteByte
  have which : d.args.hasQuote = 0 ∨ d.args.hasQuote = 1 := by
    have h := UInt8.le_iff_toNat_le.mp byte
    have h1 : (1 : UInt8).toNat = 1 := rfl
    rw [h1] at h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e | e
    · exact .inl (UInt8.toNat_inj.mp e)
    · exact .inr (UInt8.toNat_inj.mp e)
  have start := start_eq d long
  rcases which with q | q
  · have width : d.metas.length = 5 := by rw [count, q]; rfl
    rw [show byteArrayRead d.ix 1 = 0 from q] at start
    change Adapter.dispatch ACC_MEM_LO d.start = initAdapterPlain ACC_MEM_LO d.start at start
    rw [plain_eq] at start
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (show 5 ≤ d.metas.length by omega)
    obtain ⟨v, read⟩ := setup_run (auth := (1 : Fin 5)) (percProg := 2) (mkt := 3) (feed := 4) (hasQuote := false)
      (x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq width.symm)) 5)
      d.args a.args (congrArg argsOf s.data).symm (by rw [q]; rfl) ((congrArg (fun y : ByteArray => UInt64.ofNat
          y.size) s.data).trans size)
      feed named (quote := Query.pure noQuote) (q := noQuote) rfl (by
        have h := a.args.quoteFeed
        rw [q, ite_eq_right (by decide)] at h
        rw [h]
        rfl)
    refine works_of d plainAuthority.gate initPlain plainSafe plainBounded (fun _ _ _ _ => rfl) start width
        a.accounts.2 long'
      (by decide) (v := v) ⟨trivial, trivial, trivial, trivial⟩ ?_ ?_ (fun _ h => nomatch h) read rfl
    · refine (plainAuthority.matchesPda_iff _).mpr ?_
      have same : plainAuthority.canonical
          (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq width.symm)) 5) =
          some (pubkeyToBytes d.authority.key, bump) := by
        unfold PdaSeeds.canonical
        rw [show plainAuthority.flatBytes _ = seeds d.adapter.key by
            simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, plainAuthority, Query.Key.get, List.append_nil, seeds]
            rfl]
        exact found
      have eq : plainAuthority.bump
          (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq width.symm)) 5) = bump := by
        unfold PdaCheck.bump
        rw [same]
        rfl
      rw [eq]
      exact same
    · have full : UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size = Rec.Adapter.size := by
        rw [fresh.2.2.1]; decide
      have mfull : UInt64.ofNat (d.c.acctOrEmpty (d.metas[3]).key).data.size = Percolator.Rec.Market.size := by
        rw [market.2.2.1]; decide
      refine List.forall_mem_cons.2 ⟨
        { writable := fun _ => (s.writable 0).trans signed.2
          signer := fun _ => (s.signer 0).trans (decide_eq_true signed.1)
          owner := fresh.2.1.trans s.program.symm
          magic := fun _ _ h => (nomatch h)
          tag := fun _ _ h => by
            cases h
            exact fresh.2.2.2
          lamports := fun _ => fresh.1
          minSize := fun _ => by
            change Rec.Adapter.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size
            rw [full]
            exact UInt64.le_refl _
          exactSize := fun _ h => by
            cases h
            exact full },
        List.forall_mem_cons.2 ⟨
        { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
          owner := market.2.1
          tag := fun _ _ h => by
            cases h
            exact market.2.2.2
          lamports := fun _ => market.1
          minSize := fun _ => by
            change Percolator.Rec.Market.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.metas[3]).key).data.size
            rw [mfull]
            exact UInt64.le_refl _
          exactSize := fun _ h => by
            cases h
            exact mfull },
        fun _ h => (nomatch h)⟩⟩
  · have width : d.metas.length = 6 := by rw [count, q]; rfl
    rw [show byteArrayRead d.ix 1 = 1 from q] at start
    change Adapter.dispatch ACC_MEM_LO d.start = initAdapterQuote ACC_MEM_LO d.start at start
    rw [quote_eq] at start
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (show 6 ≤ d.metas.length by omega)
    obtain ⟨other, listed, live⟩ := a.quote q
    have last : 5 < d.metas.length := by omega
    have feed5 : (d.c.acctOrEmpty (d.metas[5]).key).lamports ≠ 0 := by
      have there : d.quote = some (d.accountAt (d.metas[5]) id) := by
        unfold Init.quote Attempt.passed
        rw [q, ite_eq_left rfl, List.drop_eq_getElem_cons last]
        rfl
      rw [there] at listed
      cases listed
      exact live
    obtain ⟨pins, quoted, pinId⟩ := pins_run (quote := (5 : Fin 6))
      (x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 (Nat.le_of_eq width.symm)) 6) feed5
    obtain ⟨v, read⟩ := setup_run (auth := (1 : Fin 6)) (percProg := 2) (mkt := 3) (feed := 4) (hasQuote := true)
      (x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 (Nat.le_of_eq width.symm)) 6)
      d.args a.args (congrArg argsOf s.data).symm (by rw [q]; rfl) ((congrArg (fun y : ByteArray => UInt64.ofNat
          y.size) s.data).trans size)
      feed named quoted (by
        by_cases t : d.args.quoteFeedType = FEED_PYTH_V2
        · have id : pins.id = d.args.quoteFeedId := pinId.trans (congrArg (fun b => byteArrayReadPubkey b 60) s.data)
          rw [(nonZero_iff _).mpr (id ▸ a.args.quotePinned q t), Bool.or_true]
        · rw [bne_iff_ne.mpr t, Bool.true_or])
    refine works_of d quoteAuthority.gate initQuote quoteSafe quoteBounded (fun _ _ _ _ => rfl) start width
        a.accounts.2 long'
      (by decide) (v := v) ⟨trivial, trivial, trivial, trivial⟩ ?_ ?_ (fun _ h => nomatch h) read rfl
    · refine (quoteAuthority.matchesPda_iff _).mpr ?_
      have same : quoteAuthority.canonical
          (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 (Nat.le_of_eq width.symm)) 6) =
          some (pubkeyToBytes d.authority.key, bump) := by
        unfold PdaSeeds.canonical
        rw [show quoteAuthority.flatBytes _ = seeds d.adapter.key by
            simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, quoteAuthority, Query.Key.get, List.append_nil, seeds]
            rfl]
        exact found
      have eq : quoteAuthority.bump
          (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 (Nat.le_of_eq width.symm)) 6) = bump := by
        unfold PdaCheck.bump
        rw [same]
        rfl
      rw [eq]
      exact same
    · have full : UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size = Rec.Adapter.size := by
        rw [fresh.2.2.1]; decide
      have mfull : UInt64.ofNat (d.c.acctOrEmpty (d.metas[3]).key).data.size = Percolator.Rec.Market.size := by
        rw [market.2.2.1]; decide
      refine List.forall_mem_cons.2 ⟨
        { writable := fun _ => (s.writable 0).trans signed.2
          signer := fun _ => (s.signer 0).trans (decide_eq_true signed.1)
          owner := fresh.2.1.trans s.program.symm
          magic := fun _ _ h => (nomatch h)
          tag := fun _ _ h => by
            cases h
            exact fresh.2.2.2
          lamports := fun _ => fresh.1
          minSize := fun _ => by
            change Rec.Adapter.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size
            rw [full]
            exact UInt64.le_refl _
          exactSize := fun _ h => by
            cases h
            exact full },
        List.forall_mem_cons.2 ⟨
        { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
          owner := market.2.1
          tag := fun _ _ h => by
            cases h
            exact market.2.2.2
          lamports := fun _ => market.1
          minSize := fun _ => by
            change Percolator.Rec.Market.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.metas[3]).key).data.size
            rw [mfull]
            exact UInt64.le_refl _
          exactSize := fun _ h => by
            cases h
            exact mfull },
        fun _ h => (nomatch h)⟩⟩

theorem promises : Promises := ⟨onlyIf, effect, works⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterInit."

end Percolator.Oracles.Proofs.AdapterInit
