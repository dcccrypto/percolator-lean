import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TransactionHandlerPdaWorks
import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TypedRecordLemmas
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Audit.EwmaInit

/-! Op 0 of EwmaOracle: the promises of `Percolator.Oracles.Audit.EwmaInit`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaInit

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open Percolator Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracle (nonZero)
open LeanSVM.Verify.FrameAuto
open Percolator.Oracles.Audit.EwmaInit
open Percolator.Oracles.Proofs.AdapterInit (bind_inv check_inv bind_run check_run nonZero_iff nodup_of)

svm_record_theorems Percolator.EwmaOracle.Rec.Oracle

/-- The accepted choices pass every check. -/
theorem plan_ok {a : InitArgs} {m : InitMkt} {d : UInt64} (h : (initPlan a m).eval = .ok d) :
    ((m.mark = 0 ∨ BPS_DEN ≤ m.mark) ∧ m.mark ≤ MAX_PRICE ∧ 2 ≤ m.maxMove ∧ m.maxMove ≤ BPS_DEN) ∧
    (m.mmBps ≤ m.imBps ∧ m.imBps ≤ BPS_DEN) ∧
    (a.band ≠ 0 ∧ a.band.toUInt64 * (BPS_DEN + m.mmBps) ≤ (m.imBps - m.mmBps) * BPS_DEN) ∧
    (a.mode = MODE_AFTER_HOURS ∨ a.mode = MODE_TERMINAL) ∧ hasHandler a.feedKind = true ∧
    (1 ≤ a.maxAge ∧ a.maxAge ≤ 9000 ∧ a.maxConf ≤ BPS_DEN ∧ 1 ≤ a.horizon ∧
      a.horizon ≤ MAX_MARK_HORIZON_SLOTS) ∧
    a.settleAge ≤ 9000 ∧ (a.mode = MODE_TERMINAL → hasHandler a.settleKind = true ∧
      BPS_DEN ≤ a.minSettle ∧ a.minSettle ≤ a.maxSettle ∧ a.maxSettle ≤ MAX_PRICE ∧
      1 ≤ a.settleAge ∧ a.settleConf ≤ BPS_DEN) ∧ 1 ≤ d ∧
    (m.funding ≠ 0 ∧ 0 < m.tradeFee ∧ m.tradeFee ≤ BPS_DEN ∧
      d = (m.funding >>> 48) &&& 0xFFFF ∧ (m.funding >>> 32) &&& 0xFFFF ≤ MAX_FUND_8H_BPS ∧
      evBudgetOkU64 m.maxMove ((m.funding >>> 32) &&& 0xFFFF) d m.tradeFee a.horizon = true) := by
  unfold initPlan at h
  obtain ⟨_, h1, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h2, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h3, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h4, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h5, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h6, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h7, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h8, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h9, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h10, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h11, h⟩ := Scalar.eval_ok_bind.mp h
  have h11 := Scalar.eval_ok_require.mp h11
  have h1 := Scalar.eval_ok_require.mp h1
  have h2 := Scalar.eval_ok_require.mp h2
  have h3 := Scalar.eval_ok_require.mp h3
  have h4 := Scalar.eval_ok_require.mp h4
  have h5 := Scalar.eval_ok_require.mp h5
  have h6 := Scalar.eval_ok_require.mp h6
  have h7 := Scalar.eval_ok_require.mp h7
  have h8 := Scalar.eval_ok_require.mp h8
  have h9 := Scalar.eval_ok_require.mp h9
  have h10 := Scalar.eval_ok_require.mp h10
  have h := Scalar.eval_ok_pure.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ge_iff_le, gt_iff_lt] at h1 h2 h3 h4 h6 h9 h10
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := h1
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := h6
  refine ⟨⟨r1, r2, r3, r4⟩, h2, h3, h4, h5, ⟨g1, g2, g3, g4, g5⟩,
    by simpa using h7, fun ht => ?_, ?_, ?_⟩
  · simp only [ht, bne_self_eq_false, Bool.false_or] at h8 h9
    rcases h9 with h9 | h9
    · exact absurd rfl h9
    obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩ := h9
    exact ⟨h8, s3, s4, s5, s1, s2⟩
  · rw [← h]
    exact h10.1.2
  · obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, _⟩, f5⟩ := h10
    rw [← h]
    exact ⟨f1, f2, f3, rfl, f5, h11⟩

theorem crankable : Crankable := by
  intro a m d h
  obtain ⟨⟨h1, h2, h3, h4⟩, _, _, hm, hk, ⟨_, _, _, hz, _⟩, _, ht, hd, _⟩ := plan_ok h
  refine ⟨h1, h2, h3, h4, hk, hz, hd, hm, fun t => ?_⟩
  obtain ⟨a1, a2, a3, a4, _⟩ := ht t
  exact ⟨a1, a2, a3, a4⟩

theorem feeBudget : FeeBudget := by
  intro a m d h
  obtain ⟨_, _, _, _, _, _, _, _, _, fee⟩ := plan_ok h
  exact fee

theorem limits : Limits := by
  intro a m d h
  obtain ⟨_, _, _, _, _, ⟨_, _, conf, _, horizon⟩, _, ht, _⟩ := plan_ok h
  refine ⟨conf, horizon, fun t => ?_⟩
  obtain ⟨_, _, _, _, age, settleConf⟩ := ht t
  exact ⟨age, settleConf⟩

theorem band : Band := by
  intro a m d h
  obtain ⟨_, ⟨hm, hi⟩, ⟨hb, hw⟩, _⟩ := plan_ok h
  refine ⟨hm, hi, hb, ?_⟩
  have i := UInt64.le_iff_toNat_le.mp hi
  have mm := UInt64.le_iff_toNat_le.mp hm
  have bps : BPS_DEN.toNat = 10000 := by decide
  have w := UInt64.le_iff_toNat_le.mp hw
  have e : a.band.toUInt64.toNat = a.band.toNat := UInt16.toNat_toUInt64 _
  have small : a.band.toNat < 65536 := a.band.toNat_lt
  have sum : (BPS_DEN + m.mmBps).toNat = 10000 + m.mmBps.toNat := by
    rw [UInt64.toNat_add, bps]; omega
  have left : a.band.toNat * (10000 + m.mmBps.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt small) (by omega : 10000 + m.mmBps.toNat ≤ 20000))
      (by decide)
  have right : (m.imBps.toNat - m.mmBps.toNat) * 10000 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : m.imBps.toNat - m.mmBps.toNat ≤ 10000))
      (by decide)
  rw [UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ hm, sum, e, bps,
    Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at w
  exact w

theorem ages : Ages := by
  intro a m d h
  obtain ⟨_, _, _, _, _, ⟨g1, g2, _⟩, hs, _⟩ := plan_ok h
  exact ⟨g1, g2, hs⟩


/-! ### The handler -/

variable {n : Nat} {oracle core mkt : Fin n} {read : Query (Fin n) 141 Setup}
  {signer : PdaSigner (Fin n)}

@[inline] def freshOracle {ι : Type} : AccountSpec ι :=
  { writable := true, signer := true, owner := .program, minSize := Rec.Oracle.size,
    exactSize := some Rec.Oracle.size, tag := some (0, 0) }

theorem safe : (initHandler oracle core mkt read signer).toUpdateN.Safe := by
  refine (initHandler oracle core mkt read signer).toVerifiedHandlerN.safe
    (tSpecs := fun _ => freshOracle)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  have inside : ∀ r : Percolator.EwmaOracle.Rec.Oracle, ((Percolator.EwmaOracle.Rec.Oracle.init r).words.all
      fun f => decide (f.1.toNat + 8 ≤ Percolator.EwmaOracle.Rec.Oracle.size.toNat)) = true := fun _ => rfl
  exact of_decide_eq_true (List.all_eq_true.mp (inside _) f hf)

theorem bounded (inside : ∀ x : Query.Inputs (Fin n), 141 ≤ x.ix.size →
      UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size → read.bounded x) :
    (initHandler oracle core mkt read signer).toUpdateN.Bounded := by
  refine (initHandler oracle core mkt read signer).toVerifiedHandlerN.bounded (fun p hp => ?_)
    (fun x long sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Percolator.EwmaOracle.Rec.Oracle.size.toNat by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ Percolator.Rec.Market.size.toNat by decide⟩
  · have size : UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize _ rfl
    exact inside x long size

/-! ### What the read checks and returns -/

variable {auth feed settle : Fin n}

/-- What the handler reads, from a call's accounts and data. -/
def mktOf (data : ByteArray) : InitMkt :=
  let m := Percolator.Rec.Market.readBytes data
  { mark := m.markPrice, maxMove := m.maxMoveBps, imBps := m.imBps, mmBps := m.mmBps,
    tradeFee := m.tradeFeeBps, funding := m.fundingCfg }

def expected (x : Query.Inputs (Fin n)) (core mkt feed settle : Fin n) : Setup :=
  { args := argsOf x.ix, mkt := mktOf (x.acct mkt).data,
    flags := (if nonZero (byteArrayReadPubkey x.ix 77) then FLAG_PIN_LIVE_FID else 0) |||
      (if nonZero (byteArrayReadPubkey x.ix 109) then FLAG_PIN_SETTLE_FID else 0),
    core := x.key core, market := x.key mkt,
    dex := byteArrayReadPubkey (x.acct mkt).data Percolator.Rec.Market.dexOff.toNat,
    marketId := byteArrayReadU64 (x.acct mkt).data Percolator.Rec.Market.marketIdOff.toNat, liveFeed := x.key feed,
    liveFeedOwner := (x.acct feed).owner, liveFeedId := byteArrayReadPubkey x.ix 77,
    settleFeed := x.key settle, settleFeedOwner := (x.acct settle).owner,
    settleFeedId := byteArrayReadPubkey x.ix 109 }

structure Conds (x : Query.Inputs (Fin n)) (auth core mkt feed settle : Fin n) : Prop where
  length : UInt64.ofNat x.ix.size = 141
  feed : (x.acct feed).lamports ≠ 0
  settle : (x.acct settle).lamports ≠ 0
  core : x.key core ≠ x.pid
  active : (Percolator.Rec.Market.readBytes (x.acct mkt).data).status = STATUS_ACTIVE
  named : (Percolator.Rec.Market.readBytes (x.acct mkt).data).oracleAuth = x.key auth
  band : byteArrayReadU64 x.ix 5 ≤ BPS_DEN
  pinned : (argsOf x.ix).feedKind = FEED_PYTH_V2 → byteArrayReadPubkey x.ix 77 ≠ default
  settlePinned : (argsOf x.ix).mode = MODE_TERMINAL → (argsOf x.ix).settleKind = FEED_PYTH_V2 →
    byteArrayReadPubkey x.ix 109 ≠ default

theorem setup_ok {x : Query.Inputs (Fin n)} {s : Setup}
    (h : (setup auth core mkt feed settle).eval x = .ok s) :
    Conds x auth core mkt feed settle ∧ s = expected x core mkt feed settle := by
  unfold setup at h
  obtain ⟨len, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLen := check_inv h1
  obtain ⟨l1, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cFeed := check_inv h1
  obtain ⟨l2, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cSettle := check_inv h1
  obtain ⟨same, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cCore := check_inv h1
  obtain ⟨st, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cActive := check_inv h1
  obtain ⟨named, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cNamed := check_inv h1
  obtain ⟨band, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cBand := check_inv h1
  iterate 19
    obtain ⟨_, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cPin := check_inv h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cSettlePin := check_inv h1
  iterate 8
    obtain ⟨_, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  cases Except.ok.inj h
  refine ⟨?_, rfl⟩
  simp [Query.Key.get] at cCore cNamed
  have pin : (argsOf x.ix).feedKind = FEED_PYTH_V2 → byteArrayReadPubkey x.ix 77 ≠ default := by
    intro kind
    rcases Bool.or_eq_true_iff.mp cPin with other | yes
    · exact absurd kind (bne_iff_ne.mp other)
    · exact (nonZero_iff _).mp yes
  have settlePin : (argsOf x.ix).mode = MODE_TERMINAL → (argsOf x.ix).settleKind = FEED_PYTH_V2 →
      byteArrayReadPubkey x.ix 109 ≠ default := by
    intro mode kind
    rcases Bool.or_eq_true_iff.mp cSettlePin with other | yes
    · rcases Bool.or_eq_true_iff.mp other with m | k
      · exact absurd mode (bne_iff_ne.mp m)
      · exact absurd kind (bne_iff_ne.mp k)
    · exact (nonZero_iff _).mp yes
  exact { length := by simpa using cLen, feed := by simpa using cFeed, settle := by simpa using cSettle,
          core := of_decide_eq_false cCore, active := eq_of_beq cActive,
          named := of_decide_eq_true cNamed, band := by simpa using cBand, pinned := pin, settlePinned := settlePin }

theorem setup_run {x : Query.Inputs (Fin n)} (c : Conds x auth core mkt feed settle) :
    (setup auth core mkt feed settle).eval x = .ok (expected x core mkt feed settle) := by
  unfold setup
  apply bind_run; rfl
  apply bind_run; exact check_run (beq_iff_eq.mpr c.length)
  apply bind_run; rfl
  apply bind_run; exact check_run (bne_iff_ne.mpr c.feed)
  apply bind_run; rfl
  apply bind_run; exact check_run (bne_iff_ne.mpr c.settle)
  apply bind_run; rfl
  apply bind_run; exact check_run (by exact congrArg (!·) (decide_eq_false c.core))
  apply bind_run; rfl
  apply bind_run; exact check_run (beq_iff_eq.mpr c.active)
  apply bind_run; rfl
  apply bind_run; exact check_run (by exact decide_eq_true c.named)
  apply bind_run; rfl
  apply bind_run; exact check_run (decide_eq_true c.band)
  have pin : ((argsOf x.ix).feedKind != FEED_PYTH_V2 || nonZero (byteArrayReadPubkey x.ix 77)) = true := by
    by_cases kind : (argsOf x.ix).feedKind = FEED_PYTH_V2
    · rw [(nonZero_iff _).mpr (c.pinned kind), Bool.or_true]
    · rw [bne_iff_ne.mpr kind, Bool.true_or]
  have settlePin : ((argsOf x.ix).mode != MODE_TERMINAL || (argsOf x.ix).settleKind != FEED_PYTH_V2 ||
      nonZero (byteArrayReadPubkey x.ix 109)) = true := by
    by_cases mode : (argsOf x.ix).mode = MODE_TERMINAL
    · by_cases kind : (argsOf x.ix).settleKind = FEED_PYTH_V2
      · rw [(nonZero_iff _).mpr (c.settlePinned mode kind), Bool.or_true]
      · rw [bne_iff_ne.mpr kind, Bool.or_true, Bool.true_or]
    · rw [bne_iff_ne.mpr mode, Bool.true_or, Bool.true_or]
  iterate 19 (apply bind_run; rfl)
  apply bind_run; exact check_run pin
  apply bind_run; exact check_run settlePin
  iterate 8 (apply bind_run; rfl)
  exact rfl

theorem setup_bounded (x : Query.Inputs (Fin n)) (long : 141 ≤ x.ix.size)
    (size : UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size) :
    (setup auth core mkt feed settle).bounded x := by
  unfold setup Percolator.Oracle.readDex
  repeat' first
    | exact trivial
    | apply And.intro
    | intro _ _
  all_goals first
    | exact Nat.le_trans (show _ ≤ 141 by decide) long
    | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct mkt).data.size).toNat
       rw [size]
       decide)

/-! ### How the program reaches the two handlers -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem plain_eq : initOraclePlain =
    CheckedDispatch.exactly 5 (Handler.entryPda plainAuthority initPlain) := by
  funext input
  unfold initOraclePlain
  refine congrArg (fun e => CheckedDispatch.exactly 5 e Err.invalidArgument input) ?_
  funext i
  exact DslEvent.verifiedBody_eq _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem settle_eq : initOracleSettle =
    CheckedDispatch.exactly 6 (Handler.entryPda settleAuthority initSettle) := by
  funext input
  unfold initOracleSettle
  refine congrArg (fun e => CheckedDispatch.exactly 6 e Err.invalidArgument input) ?_
  funext i
  exact DslEvent.verifiedBody_eq _ _

theorem dispatch_eq : Percolator.EwmaOracle.dispatch = CheckedDispatch.dispatchRows
    [(0, Percolator.EwmaOracle.init), (1, Percolator.EwmaOracle.handleCrank), (2,
        Percolator.EwmaOracle.handleTriggerSettle)] PErr.invalidInstruction :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem routed : Attempt.Routes Percolator.EwmaOracle.dispatch 0 Percolator.EwmaOracle.init := by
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
  rw [dispatch_eq]
  unfold CheckedDispatch.dispatchRows
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

/-- `Init` chooses by the second byte: whether there is a settle feed of its own. -/
theorem init_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem) :
    Percolator.EwmaOracle.init ACC_MEM_LO st =
      if 2 ≤ ix.size then
        CheckedDispatch.selectOp [((0 : UInt8), initOraclePlain), (1, initOracleSettle)]
          Err.invalidInstructionData (byteArrayRead ix 1) ACC_MEM_LO st
      else .err Err.invalidInstructionData st := by
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have size : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  unfold Percolator.EwmaOracle.init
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

theorem size_of_exact (d : Init) (i : Nat) (listed : i < d.metas.length) {w : UInt64}
    (exact_ : UInt64.ofNat (d.c.acctOrEmpty (d.metas[i]).key).data.size = w) :
    (d.c.acctOrEmpty (d.metas[i]).key).data.size = w.toNat := by
  have small : (d.c.acctOrEmpty (d.metas[i]).key).data.size < 2 ^ 64 := by
    have bound := d.fits.2.1 (d.metas[i]) (List.getElem_mem _)
    change (d.c.acctOrEmpty (d.metas[i]).key).data.size < _
    omega
  rw [← exact_, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem canonical_of {m : Nat} (d : Init) (check : PdaCheck (Fin m)) (x : Query.Inputs (Fin m))
    (flat : check.flatBytes x = seeds d.oracle.key) (prog : check.prog.get x = d.pid)
    (acct : x.key check.account = d.authority.key) (address : check.matchesPda x = true) :
    CanonicalBump (seeds d.oracle.key) d.pid d.authority.key (check.bump x) := by
  have found := (check.matchesPda_iff x).mp address
  unfold PdaSeeds.canonical at found
  rw [flat, prog, acct] at found
  exact found

/-- One of the two handlers succeeded: what follows. -/
theorem of_handler {m : Nat} (d : Init) (check : PdaGate (Fin m))
    (h : PdaSigner (Fin m) → UInt64 → Handler 1 (Fin m) 141 Setup UInt64)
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
      ∃ s decay, Saw x d.c d.metas d.sg d.ix d.pid ∧ check.matchesPda x = true ∧ (∀ p ∈ g.specs, p.2.Sat x p.1) ∧
        g.read.eval x = .ok s ∧ (g.compute s d.c.slot).eval = .ok decay ∧ d.Distinct ∧ d.calls = [] ∧
        Wrote d.c d.committed d.pid
          (List.ofFn fun i => (x.key (g.targets i), (g.fields i s d.c.slot decay).words)) := by
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits ran fits
  obtain ⟨_, v, _, b, _, _, _, _, _, read', _, _, slots, _⟩ := Handler.ran_pda h safe bound d.fits ran fits
  obtain ⟨_, s, decay, saw, address, sat, read, computed, _, noCalls, wrote⟩ :=
    Handler.ran_pda_no_call h safe bound quiet d.fits ran fits
  refine ⟨count, s, decay, saw, address, sat, read, computed, ?_, noCalls, wrote⟩
  refine nodup_of d.metas count fun i j ne same => ne ?_
  have ni := (slots i).1
  have nj := (slots j).1
  exact Fin.ext (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex m (Nat.le_of_eq count.symm) i).isLt
    (prefixIndex m (Nat.le_of_eq count.symm) j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) same)

/-- What the two account specs say. -/
structure Accounts {n : Nat} (x : Query.Inputs (Fin n)) (oracle core mkt : Fin n) : Prop where
  signed : x.signer oracle = true
  writable : x.writable oracle = true
  owned : (x.acct oracle).owner = x.pid
  live : (x.acct oracle).lamports ≠ 0
  size : UInt64.ofNat (x.acct oracle).data.size = Percolator.EwmaOracle.Rec.Oracle.size
  tag : byteArrayReadU32 (x.acct oracle).data 0 = 0
  marketOwner : (x.acct mkt).owner = x.key core
  marketLive : (x.acct mkt).lamports ≠ 0
  marketSize : UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size
  marketTag : byteArrayReadU32 (x.acct mkt).data 0 = MAGIC_MARKET

theorem accounts_of {n : Nat} {x : Query.Inputs (Fin n)} {oracle core mkt : Fin n}
    {read : Query (Fin n) 141 Setup} {signer : PdaSigner (Fin n)}
    (sat : ∀ p ∈ (initHandler oracle core mkt read signer).specs, p.2.Sat x p.1) :
    Accounts x oracle core mkt := by
  have a : (freshOracle (ι := Fin n)).Sat x oracle := sat _ (List.Mem.head _)
  have m := sat _ (List.Mem.tail _ (List.Mem.head _))
  have live : (x.acct oracle).lamports ≠ 0 := a.lamports (by rfl)
  have marketLive : (x.acct mkt).lamports ≠ 0 := m.lamports (by rfl)
  exact ⟨a.signer rfl, a.writable rfl, a.owner, live,
    (a.exactSize Rec.Oracle.size rfl).trans (by decide), a.tag 0 0 rfl, m.owner, marketLive,
    m.exactSize Percolator.Rec.Market.size rfl, m.tag 0 Percolator.Rec.Market.marker rfl⟩

theorem plainBounded {slot : UInt64} (signer : PdaSigner (Fin 5)) : (initPlain signer slot).toUpdateN.Bounded :=
  bounded fun x long size => setup_bounded x long size

theorem settleBounded {slot : UInt64} (signer : PdaSigner (Fin 6)) : (initSettle signer slot).toUpdateN.Bounded :=
  bounded fun x long size => setup_bounded x long size

theorem plainSafe {slot : UInt64} (signer : PdaSigner (Fin 5)) : (initPlain signer slot).toUpdateN.Safe :=
  safe

theorem settleSafe {slot : UInt64} (signer : PdaSigner (Fin 6)) : (initSettle signer slot).toUpdateN.Safe :=
  safe

/-- The handler that the second byte chooses ran. -/
theorem chosen (d : Init) (ok : d.ok) :
    (d.hasSettle = 0 ∧ RanCalling initOraclePlain d.c d.metas d.sg d.ix d.pid d.committed d.calls) ∨
    (d.hasSettle = 1 ∧ RanCalling initOracleSettle d.c d.metas d.sg d.ix d.pid d.committed d.calls) := by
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

/-- Everything a successful Init established, for either number of accounts. -/
structure Ran (d : Init) (s : Setup) (bump : UInt8) (decay : UInt64) : Prop where
  allowed : d.Allowed
  canonical : CanonicalBump (seeds d.oracle.key) d.pid d.authority.key bump
  planned : (initPlan d.args d.mkt).eval = .ok decay
  record : newOracle s bump d.c.slot decay = d.record bump decay
  wrote : Wrote d.c d.committed d.pid
    [(d.oracle.key, (Percolator.EwmaOracle.Rec.Oracle.init (newOracle s bump d.c.slot decay)).words)]
  calls : d.calls = []

/-- The settle feed, as the handler sees it at account `i`. -/
def SettleSide {n : Nat} (d : Init) (x : Query.Inputs (Fin n)) (settle : Fin n) : Prop :=
  x.key settle = d.settle.key ∧ (x.acct settle).owner = d.settle.old.owner ∧
    (x.acct settle).lamports = d.settle.old.lamports

theorem expected_record (d : Init) (bump : UInt8) (decay : UInt64) {n : Nat}
    (x : Query.Inputs (Fin n)) (core mkt feed settle : Fin n) (data : x.ix = d.ix)
    (hcore : x.key core = d.core.key) (hmkt : x.key mkt = d.market.key)
    (market : (x.acct mkt).data = (d.c.acctOrEmpty d.market.key).data)
    (before : d.market.before = Percolator.Rec.Market.readBytes (d.c.acctOrEmpty d.market.key).data)
    (hfeed : x.key feed = d.feed.key) (howner : (x.acct feed).owner = d.feed.old.owner)
    (side : SettleSide d x settle) :
    newOracle (expected x core mkt feed settle) bump d.c.slot decay = d.record bump decay ∧
      (expected x core mkt feed settle).args = d.args ∧ (expected x core mkt feed settle).mkt = d.mkt := by
  have args : (expected x core mkt feed settle).args = d.args := by
    change argsOf x.ix = argsOf d.ix
    rw [data]
  have mkts : (expected x core mkt feed settle).mkt = d.mkt := by
    change mktOf (x.acct mkt).data = d.mkt
    unfold Init.mkt
    rw [market, before]
    rfl
  refine ⟨?_, args, mkts⟩
  have flags : (expected x core mkt feed settle).flags = flagsOf d := by
    change (_ ||| _ : UInt8) = _
    unfold flagsOf Init.feedId Init.settleFeedId
    rw [data]
    simp only [nonZero_iff]
  unfold newOracle Init.record
  simp only [flags, args, mkts]
  simp only [expected, data, hcore, hmkt, hfeed, howner, side.1, side.2.1, Init.feedId, Init.settleFeedId, market,
    before]
  rfl

/-- The two handlers, given what they checked. -/
theorem allowed_of (d : Init) {n : Nat} (x : Query.Inputs (Fin n)) (auth core mkt feed settle : Fin n)
    (data : x.ix = d.ix) (checked : Conds x auth core mkt feed settle)
    (byte : d.hasSettle ≤ 1) (count : d.metas.length = 5 + (if d.hasSettle = 1 then 1 else 0))
    (distinct : d.Distinct) (decay : UInt64) (planned : (initPlan d.args d.mkt).eval = .ok decay)
    (signed : d.oracle.signed ∧ d.oracle.writable)
    (fresh : IsRecord d.oracle.old d.pid Percolator.EwmaOracle.Rec.Oracle.size 0)
    (market : IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.MAGIC_MARKET)
    (authority : AtCanonical (seeds d.oracle.key) d.pid d.authority.key)
    (hcore : x.key core = d.core.key) (pid : x.pid = d.pid) (hauth : x.key auth = d.authority.key)
    (mdata : (x.acct mkt).data = (d.c.acctOrEmpty d.market.key).data)
    (before : d.market.before = Percolator.Rec.Market.readBytes (d.c.acctOrEmpty d.market.key).data)
    (feedLive : (x.acct feed).lamports = d.feed.old.lamports) (side : SettleSide d x settle) :
    d.Allowed := by
  have len : d.ix.size = 141 := by
    have h := congrArg UInt64.toNat checked.length
    rw [data] at h
    exact (CommitCoverage.fullBundle (progId := d.pid) d.fits).ixSlice_len_toNat.symm.trans h
  refine
    { accounts := ⟨count, distinct⟩, length := len, settleByte := byte, band := data ▸ checked.band,
      plan := ⟨decay, planned⟩, signed, fresh, authority, market,
      core := fun e => checked.core ((hcore.trans e).trans pid.symm), active := ?_, named := ?_,
      pinned := by have h := checked.pinned; rw [data] at h; exact h,
      settlePinned := by have h := checked.settlePinned; rw [data] at h; exact h,
      feeds := ⟨feedLive ▸ checked.feed, side.2.2 ▸ checked.settle⟩ }
  · rw [before]
    exact (congrArg (fun b => (Percolator.Rec.Market.readBytes b).status) mdata).symm.trans checked.active
  · rw [before]
    exact (congrArg (fun b => (Percolator.Rec.Market.readBytes b).oracleAuth) mdata).symm.trans
      (checked.named.trans hauth)

theorem ran (d : Init) (ok : d.ok) : ∃ s bump decay, Ran d s bump decay := by
  rcases chosen d ok with ⟨byte, run⟩ | ⟨byte, run⟩
  · rw [plain_eq] at run
    obtain ⟨count, s, decay, saw, address, sat, read, computed, distinct, calls, wrote⟩ :=
      of_handler d plainAuthority.gate initPlain plainSafe plainBounded (fun _ _ _ _ => rfl) run (by decide)
    obtain ⟨checked, rfl⟩ := setup_ok read
    have acc := accounts_of sat
    have found := canonical_of d plainAuthority _ (by
      simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, plainAuthority, Query.Key.get, List.append_nil, seeds]
      rfl) saw.program rfl address
    have same : d.settle = d.feed := by
      unfold Init.settle
      rw [byte]
      rfl
    have side : SettleSide d (trailingInputs d.c d.metas d.sg d.ix d.pid
        (prefixIndex 5 (Nat.le_of_eq count.symm)) 5) 4 := by
      unfold SettleSide
      rw [same]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨record, args, mkts⟩ := expected_record d
      (plainAuthority.bump (trailingInputs d.c d.metas d.sg d.ix d.pid
        (prefixIndex 5 (Nat.le_of_eq count.symm)) 5)) decay
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq count.symm)) 5) 2 3 4 4
      saw.data rfl rfl rfl rfl rfl rfl side
    have planned : (initPlan d.args d.mkt).eval = .ok decay := by
      rw [← args, ← mkts]
      exact computed
    refine ⟨_, _, _, ?_, found, planned, record, wrote, calls⟩
    refine allowed_of d _ 1 2 3 4 4 saw.data checked (by rw [byte]; decide) (by rw [byte]; exact count)
      distinct decay planned ⟨?_, ?_⟩ ?_ ?_ ⟨_, found⟩ rfl saw.program rfl rfl rfl rfl side
    · change d.oracle.key ∈ d.sg
      exact of_decide_eq_true ((saw.signer 0).symm.trans acc.signed)
    · exact (saw.writable 0).symm.trans acc.writable
    · exact ⟨acc.live, acc.owned.trans saw.program, size_of_exact d 0 (by omega) acc.size, acc.tag⟩
    · exact ⟨acc.marketLive, acc.marketOwner, size_of_exact d 3 (by omega) acc.marketSize, acc.marketTag⟩
  · rw [settle_eq] at run
    obtain ⟨count, s, decay, saw, address, sat, read, computed, distinct, calls, wrote⟩ :=
      of_handler d settleAuthority.gate initSettle settleSafe settleBounded (fun _ _ _ _ => rfl) run (by decide)
    obtain ⟨checked, rfl⟩ := setup_ok read
    have acc := accounts_of sat
    have found := canonical_of d settleAuthority _ (by
      simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, settleAuthority, Query.Key.get, List.append_nil, seeds]
      rfl) saw.program rfl address
    have len : 5 < d.metas.length := by omega
    have own : d.settle = d.accountAt d.metas[5] id := by
      unfold Init.settle Attempt.passed
      rw [byte, ite_eq_left rfl, List.drop_eq_getElem_cons len]
      rfl
    have side : SettleSide d (trailingInputs d.c d.metas d.sg d.ix d.pid
        (prefixIndex 6 (Nat.le_of_eq count.symm)) 6) 5 := by
      unfold SettleSide
      rw [own]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨record, args, mkts⟩ := expected_record d
      (settleAuthority.bump (trailingInputs d.c d.metas d.sg d.ix d.pid
        (prefixIndex 6 (Nat.le_of_eq count.symm)) 6)) decay
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 (Nat.le_of_eq count.symm)) 6) 2 3 4 5
      saw.data rfl rfl rfl rfl rfl rfl side
    have planned : (initPlan d.args d.mkt).eval = .ok decay := by
      rw [← args, ← mkts]
      exact computed
    refine ⟨_, _, _, ?_, found, planned, record, wrote, calls⟩
    refine allowed_of d _ 1 2 3 4 5 saw.data checked (by rw [byte]; decide) (by rw [byte]; exact count)
      distinct decay planned ⟨?_, ?_⟩ ?_ ?_ ⟨_, found⟩ rfl saw.program rfl rfl rfl rfl side
    · change d.oracle.key ∈ d.sg
      exact of_decide_eq_true ((saw.signer 0).symm.trans acc.signed)
    · exact (saw.writable 0).symm.trans acc.writable
    · exact ⟨acc.live, acc.owned.trans saw.program, size_of_exact d 0 (by omega) acc.size, acc.tag⟩
    · exact ⟨acc.marketLive, acc.marketOwner, size_of_exact d 3 (by omega) acc.marketSize, acc.marketTag⟩

/-! ### Init leaves every oracle alone -/

/-- A successful Init writes only an account whose marker was 0. -/
theorem keeps_marked {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Percolator.EwmaOracle.init c ms sg ix pid c' calls) {k : Pubkey} {a : ChainAcct}
    (get : c.accts k = some a) (marked : byteArrayReadU32 a.data 0 ≠ 0) : c'.accts k = some a := by
  have either : RanCalling initOraclePlain c ms sg ix pid c' calls ∨
      RanCalling initOracleSettle c ms sg ix pid c' calls := by
    obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done,
      after, recorded⟩ := ran
    rw [init_run bounds same] at done
    split at done
    rotate_left
    · exact nomatch done
    simp only [CheckedDispatch.selectOp] at done
    split at done
    · exact .inl ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done,
        after, recorded⟩
    split at done
    · exact .inr ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done,
        after, recorded⟩
    · exact nomatch done
  have kept : ∀ {m : Nat} (check : PdaGate (Fin m))
      (h : PdaSigner (Fin m) → UInt64 → Handler 1 (Fin m) 141 Setup UInt64)
      {dupErr : UInt64} {owned : check.seeds.prog = .program}
      (_ : ∀ signer, (h signer c.slot).toUpdateN.Safe) (_ : ∀ signer, (h signer c.slot).toUpdateN.Bounded)
      (_ : ∀ signer v new p, (h signer c.slot).after v c.slot new p = Pure.pure ())
      (oracle : Fin m)
      (_ : ∀ signer i, (h signer c.slot).targets i = oracle)
      (_ : ∀ signer x, (∀ p ∈ (h signer c.slot).specs, p.2.Sat x p.1) → byteArrayReadU32 (x.acct oracle).data 0 = 0)
      (_ : RanCalling (CheckedDispatch.exactly m (Handler.entryPda check h dupErr owned)) c ms sg ix pid c' calls)
      (_ : m < 2 ^ 64), c'.accts k = some a := by
    intro m check h dupErr owned safe bound quiet oracle target fresh run fits
    obtain ⟨count, run⟩ := RanCalling.exactly bounds run fits
    obtain ⟨_, s, decay, saw, _, sat, _, _, _, _, wrote⟩ :=
      Handler.ran_pda_no_call h safe bound quiet bounds run fits
    refine wrote.kept k a get fun member => ?_
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp] at member
    obtain ⟨i, is⟩ := member
    rw [target] at is
    refine marked ?_
    have h0 := fresh _ _ sat
    rw [saw.acct oracle, is] at h0
    unfold Chain.acctOrEmpty at h0
    rwa [get] at h0
  rcases either with run | run
  · rw [plain_eq] at run
    exact kept plainAuthority.gate initPlain plainSafe plainBounded (fun _ _ _ _ => rfl) 0 (fun _ _ => rfl)
      (fun _ _ sat => (accounts_of sat).tag) run (by decide)
  · rw [settle_eq] at run
    exact kept settleAuthority.gate initSettle settleSafe settleBounded (fun _ _ _ _ => rfl) 0 (fun _ _ => rfl)
      (fun _ _ sat => (accounts_of sat).tag) run (by decide)

/-! ### The promises -/

theorem onlyIf : ∀ d : Init, d.ok → d.Allowed := fun d ok =>
  have ⟨_, _, _, r⟩ := ran d ok
  r.allowed

theorem effect : Effect := by
  intro d ok
  obtain ⟨s, bump, decay, r⟩ := ran d ok
  have fresh := r.allowed.fresh
  obtain ⟨found, has⟩ : ∃ found, d.c.accts d.oracle.key = some found := by
    cases h : d.c.accts d.oracle.key with
    | some found => exact ⟨found, rfl⟩
    | none =>
      have live : (d.c.acctOrEmpty d.oracle.key).lamports ≠ 0 := fresh.1
      simp only [Chain.acctOrEmpty, h] at live
      exact absurd rfl live
  have old : d.oracle.old = found := by
    change d.c.acctOrEmpty d.oracle.key = found
    simp [Chain.acctOrEmpty, has]
  rw [old] at fresh
  have new := r.wrote.written _ (List.mem_singleton.mpr rfl) found has
  have committed : d.oracle.committed =
      { found with data := afterWrites found (Percolator.EwmaOracle.Rec.Oracle.init (newOracle s bump d.c.slot
          decay)).words } := by
    change d.committed.acctOrEmpty d.oracle.key = _
    simp only [Chain.acctOrEmpty, new]
  have now : d.oracle.new = d.oracle.committed := by
    change d.after.acctOrEmpty d.oracle.key = d.committed.acctOrEmpty d.oracle.key
    have run : d.after = LeanSVM.Verify.removeEmptied d.c d.committed := by
      obtain ⟨post, run⟩ := ok
      unfold Attempt.after
      rw [run]
    have live : found.lamports ≠ 0 := fresh.1
    have was : d.c.acctOrEmpty d.oracle.key = found := old
    rw [run]
    simp only [Chain.acctOrEmpty, LeanSVM.Verify.removeEmptied, new, has, live, false_and, ↓reduceIte]
  have fit : Percolator.EwmaOracle.Rec.Oracle.size.toNat ≤ found.data.size := by
    rw [show found.data.size = Percolator.EwmaOracle.Rec.Oracle.size.toNat from fresh.2.2.1]
    exact Nat.le_refl _
  refine ⟨⟨bump, decay, r.canonical, r.planned, ?_⟩, ?_, ?_, fun k out => r.wrote.others k (by simpa using out),
      r.calls⟩
  · change Percolator.EwmaOracle.Rec.Oracle.readBytes d.oracle.new.data = d.record bump decay
    rw [now, committed, ← r.record, TypedRecord.afterWrites_eq]
    exact Percolator.EwmaOracle.Rec.Oracle.readBytes_init _ _ fit
  · rw [now, committed, TypedRecord.afterWrites_eq]
    exact Percolator.EwmaOracle.Rec.Oracle.init_marker _ _ fit
  · refine ⟨by rw [old]; exact fresh.1, ?_, ?_⟩
    · rw [now, committed, old]
    · rw [now, committed, old, TypedRecord.afterWrites_eq]
      exact DslLifecycle.applyWordsBytes_size _ _

/-! ### An allowed Init succeeds -/

theorem works_of {m : Nat} (d : Init) (check : PdaGate (Fin m))
    (h : PdaSigner (Fin m) → UInt64 → Handler 1 (Fin m) 141 Setup UInt64) {dupErr : UInt64}
    {owned : check.seeds.prog = .program}
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ signer v new p, (h signer d.c.slot).after v d.c.slot new p = Pure.pure ())
    (start : Percolator.EwmaOracle.dispatch ACC_MEM_LO d.start =
      CheckedDispatch.exactly m (Handler.entryPda check h dupErr owned) Err.invalidArgument ACC_MEM_LO d.start)
    (count : d.metas.length = m) (distinct : d.Distinct) (long : 141 ≤ d.ix.size) (fits : m < 2 ^ 64) :
    let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex m (Nat.le_of_eq count.symm)) m
    let g := h (check.signer x) d.c.slot
    ∀ {v : Setup} {decay : UInt64}, check.bounded x → check.matchesPda x = true → (∀ p ∈ g.specs, p.2.Sat x p.1) →
      (∀ p ∈ g.distinct, x.key p.1 ≠ x.key p.2) → g.read.eval x = .ok v →
      (g.compute v d.c.slot).eval = .ok decay → d.ok := by
  intro x g v decay bounded pda sat apart read computed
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
    Percolator.EwmaOracle.dispatch ACC_MEM_LO d.start =
      CheckedDispatch.selectOp [((0 : UInt8), initOraclePlain), (1, initOracleSettle)]
        Err.invalidInstructionData (byteArrayRead d.ix 1) ACC_MEM_LO d.start := by
  rw [routed _ _ _ _ _ d.start d.fits rfl d.opcode.1 d.opcode.2, init_run (st := d.start) d.fits rfl, ite_eq_left long]

theorem works : ∀ d : Init, d.Allowed → d.ok := by
  intro d a
  have count := a.accounts.1
  have long : 2 ≤ d.ix.size := by rw [a.length]; decide
  have long' : 141 ≤ d.ix.size := by rw [a.length]; exact Nat.le_refl _
  have size : UInt64.ofNat d.ix.size = 141 := by rw [a.length]; rfl
  have h0 : 0 < d.metas.length := by omega
  have h3 : 3 < d.metas.length := by omega
  have h4 : 4 < d.metas.length := by omega
  have fresh : IsRecord (d.c.acctOrEmpty (d.metas[0]).key) d.pid Percolator.EwmaOracle.Rec.Oracle.size 0 := a.fresh
  have market : IsRecord (d.c.acctOrEmpty (d.metas[3]).key) d.core.key Percolator.Rec.Market.size
      Percolator.MAGIC_MARKET := a.market
  have before : d.market.before =
      Percolator.Rec.Market.readBytes (d.c.acctOrEmpty (d.metas[3]).key).data := rfl
  have named := a.named
  rw [before] at named
  have active := a.active
  rw [before] at active
  have feed : (d.c.acctOrEmpty (d.metas[4]).key).lamports ≠ 0 := a.feeds.1
  have signed := a.signed
  obtain ⟨bump, found⟩ := a.authority
  obtain ⟨decay, planned⟩ := a.plan
  have byte := a.settleByte
  have which : d.hasSettle = 0 ∨ d.hasSettle = 1 := by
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
    change Percolator.EwmaOracle.dispatch ACC_MEM_LO d.start = initOraclePlain ACC_MEM_LO d.start at start
    rw [plain_eq] at start
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (show 5 ≤ d.metas.length by omega)
    have same : d.settle = d.feed := by
      unfold Init.settle
      rw [q]
      rfl
    have side : SettleSide d (trailingInputs d.c d.metas d.sg d.ix d.pid
        (prefixIndex 5 (Nat.le_of_eq width.symm)) 5) 4 := by
      unfold SettleSide
      rw [same]
      exact ⟨rfl, rfl, rfl⟩
    have conds : Conds (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq width.symm)) 5)
        1 2 3 4 4 :=
      { length := (congrArg (fun y : ByteArray => UInt64.ofNat y.size) s.data).trans size, feed, settle := feed,
        core := fun e => a.core (e.trans s.program), active, named,
        band := (congrArg (fun y => byteArrayReadU64 y 5) s.data).symm ▸ a.band,
        pinned := s.data ▸ a.pinned, settlePinned := s.data ▸ a.settlePinned }
    have read := setup_run conds
    obtain ⟨_, args, mkts⟩ := expected_record d bump decay
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq width.symm)) 5) 2 3 4 4
      s.data rfl rfl rfl rfl rfl rfl side
    refine works_of d plainAuthority.gate initPlain plainSafe plainBounded (fun _ _ _ _ => rfl) start width
        a.accounts.2 long'
      (by decide) (decay := decay) ⟨trivial, trivial, trivial, trivial⟩ ?_ ?_ (fun _ h => nomatch h) read
      (by
        change (initPlan _ _).eval = .ok decay
        rw [args, mkts]
        exact planned)
    · refine (plainAuthority.matchesPda_iff _).mpr ?_
      have same : plainAuthority.canonical
          (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq width.symm)) 5) =
          some (pubkeyToBytes d.authority.key, bump) := by
        unfold PdaSeeds.canonical
        rw [show plainAuthority.flatBytes _ = seeds d.oracle.key by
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
    · have full : UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size = Rec.Oracle.size := by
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
            change Rec.Oracle.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size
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
    change Percolator.EwmaOracle.dispatch ACC_MEM_LO d.start = initOracleSettle ACC_MEM_LO d.start at start
    rw [settle_eq] at start
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (show 6 ≤ d.metas.length by omega)
    have last : 5 < d.metas.length := by omega
    have own : d.settle = d.accountAt (d.metas[5]) id := by
      unfold Init.settle Attempt.passed
      rw [q, ite_eq_left rfl, List.drop_eq_getElem_cons last]
      rfl
    have side : SettleSide d (trailingInputs d.c d.metas d.sg d.ix d.pid
        (prefixIndex 6 (Nat.le_of_eq width.symm)) 6) 5 := by
      unfold SettleSide
      rw [own]
      exact ⟨rfl, rfl, rfl⟩
    have settleFeed : (d.c.acctOrEmpty (d.metas[5]).key).lamports ≠ 0 := by
      have h := a.feeds.2
      rw [own] at h
      exact h
    have conds : Conds (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 (Nat.le_of_eq width.symm)) 6)
        1 2 3 4 5 :=
      { length := (congrArg (fun y : ByteArray => UInt64.ofNat y.size) s.data).trans size, feed, settle := settleFeed,
        core := fun e => a.core (e.trans s.program), active, named,
        band := (congrArg (fun y => byteArrayReadU64 y 5) s.data).symm ▸ a.band,
        pinned := s.data ▸ a.pinned, settlePinned := s.data ▸ a.settlePinned }
    have read := setup_run conds
    obtain ⟨_, args, mkts⟩ := expected_record d bump decay
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 (Nat.le_of_eq width.symm)) 6) 2 3 4 5
      s.data rfl rfl rfl rfl rfl rfl side
    refine works_of d settleAuthority.gate initSettle settleSafe settleBounded (fun _ _ _ _ => rfl) start width
        a.accounts.2 long'
      (by decide) (decay := decay) ⟨trivial, trivial, trivial, trivial⟩ ?_ ?_ (fun _ h => nomatch h) read
      (by
        change (initPlan _ _).eval = .ok decay
        rw [args, mkts]
        exact planned)
    · refine (settleAuthority.matchesPda_iff _).mpr ?_
      have same : settleAuthority.canonical
          (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 (Nat.le_of_eq width.symm)) 6) =
          some (pubkeyToBytes d.authority.key, bump) := by
        unfold PdaSeeds.canonical
        rw [show settleAuthority.flatBytes _ = seeds d.oracle.key by
            simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, settleAuthority, Query.Key.get, List.append_nil, seeds]
            rfl]
        exact found
      have eq : settleAuthority.bump
          (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 (Nat.le_of_eq width.symm)) 6) = bump := by
        unfold PdaCheck.bump
        rw [same]
        rfl
      rw [eq]
      exact same
    · have full : UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size = Rec.Oracle.size := by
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
            change Rec.Oracle.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size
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

theorem whoCan : Init.WhoCan := fun d => ⟨onlyIf d, works d⟩

theorem initPromises : InitPromises := { feeBudget, limits, crankable, band, ages, whoCan, effect }

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaInit."

end Percolator.Oracles.Proofs.EwmaInit
