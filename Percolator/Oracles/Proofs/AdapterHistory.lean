import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.DslSubWordAndSize
import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Audit.AdapterHistory
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Proofs.AdapterRecordProgram
import Percolator.Oracles.Proofs.AdapterCrankProgram

/-!
# Percolator.Oracles.Proofs.AdapterHistory

From the sentences about one record and one crank to every history.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterHistory

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle
  Percolator.OracleAdapter HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open Percolator.Oracles.Audit.AdapterHistory Percolator.Oracles.Audit.AdapterRecordProgram
open LeanSVM.Verify.DslSubWordAndSize (byteArrayReadU16_congr byteArrayReadU32_congr
  byteArrayReadU64_congr byteArrayReadPubkey_congr)

/-! ### Which handler ran -/

def rows : CheckedDispatch.OpcodeRows :=
  [(0, Adapter.init), (1, crankAdapter), (2, Adapter.record)]

theorem dispatch_eq : Adapter.dispatch = CheckedDispatch.dispatchRows rows PErr.invalidInstruction :=
  funext fun _ => rfl

/-- `Record` chooses by the second byte: the format and the side. -/
theorem record_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem) :
    Adapter.record ACC_MEM_LO st =
      if 2 ≤ ix.size then
        CheckedDispatch.selectOp recordEntries OErr.badFeedFormat (byteArrayRead ix 1) ACC_MEM_LO st
      else .err Err.invalidInstructionData st := by
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have size : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  unfold Adapter.record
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
  · have short : ¬ UInt64.ofNat ix.size ≥ 2 := fun h => long (size ▸ UInt64.le_iff_toNat_le.mp h)
    simp only [ite_eq_right long, SolanaM.require, decide_eq_false short, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, SolanaM.bind, SolanaM.fail]

/-- One of the eight record entries ran. -/
theorem record_row {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Adapter.record c ms sg ix pid c' calls) :
    2 ≤ ix.size ∧ ∃ h, (byteArrayRead ix 1, h) ∈ recordEntries ∧ RanCalling h c ms sg ix pid c' calls := by
  obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done,
    after, recorded⟩ := ran
  rw [record_run bounds same] at done
  split at done
  rotate_left
  · exact nomatch done
  rename_i long
  obtain ⟨h, member, ok⟩ := (CheckedDispatch.selectOp_iff (by decide)).mp done
  exact ⟨long, h, member, st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy,
    unlinked, ok, after, recorded⟩

theorem onlyThreeInstructions : OnlyThreeInstructions := by
  intro c c' ms sg ix pid calls bounds ran
  rw [dispatch_eq] at ran
  obtain ⟨long, h, member, row⟩ := RanCalling.row bounds ran
  refine ⟨long, ?_⟩
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact .inl ⟨e, row⟩
  · exact .inr (.inl ⟨e, row⟩)
  · obtain ⟨two, found⟩ := record_row bounds row
    exact .inr (.inr ⟨e, two, found⟩)

/-- A successful `[2, ..]` ran `record`. -/
theorem ran_record {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Adapter.dispatch c ms sg ix pid c' calls) (two : byteArrayRead ix 0 = 2) :
    RanCalling Adapter.record c ms sg ix pid c' calls := by
  rw [dispatch_eq] at ran
  obtain ⟨_, handler, listed, run⟩ := RanCalling.row bounds ran
  rw [two] at listed
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at listed
  rcases listed with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, rfl⟩
  · exact absurd bad (by decide)
  · exact absurd bad (by decide)
  · exact run

/-! ### Init calls nothing and does not touch an adapter -/

theorem init_quiet {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Adapter.init c ms sg ix pid c' calls) :
    calls = [] ∧ ∀ (k : Pubkey) (a : ChainAcct), c.accts k = some a → byteArrayReadU32 a.data 0 ≠ 0 →
      c'.accts k = some a := by
  have either : RanCalling initAdapterPlain c ms sg ix pid c' calls ∨
      RanCalling initAdapterQuote c ms sg ix pid c' calls := by
    obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done,
      after, recorded⟩ := ran
    rw [AdapterInit.init_run bounds same] at done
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
      (h : PdaSigner (Fin m) → UInt64 → Handler 1 (Fin m) 109 AdapterSetup Unit)
      {dupErr : UInt64} {owned : check.seeds.prog = .program}
      (_ : ∀ signer, (h signer c.slot).toUpdateN.Safe) (_ : ∀ signer, (h signer c.slot).toUpdateN.Bounded)
      (_ : ∀ signer v new p, (h signer c.slot).after v c.slot new p = Pure.pure ())
      (adp : Fin m)
      (_ : ∀ signer i, (h signer c.slot).targets i = adp)
      (_ : ∀ signer x, (∀ p ∈ (h signer c.slot).specs, p.2.Sat x p.1) → byteArrayReadU32 (x.acct adp).data 0 = 0)
      (_ : RanCalling (CheckedDispatch.exactly m (Handler.entryPda check h dupErr owned)) c ms sg ix pid c' calls)
      (_ : m < 2 ^ 64), calls = [] ∧ ∀ (k : Pubkey) (a : ChainAcct), c.accts k = some a →
        byteArrayReadU32 a.data 0 ≠ 0 → c'.accts k = some a := by
    intro m check h dupErr owned safe bound quiet adp target fresh run fits
    obtain ⟨count, run⟩ := RanCalling.exactly bounds run fits
    obtain ⟨_, s, _, saw, _, sat, _, _, _, noCalls, wrote⟩ :=
      Handler.ran_pda_no_call h safe bound quiet bounds run fits
    refine ⟨noCalls, fun k a get marked => ?_⟩
    refine wrote.kept k a get fun member => ?_
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp] at member
    obtain ⟨i, is⟩ := member
    rw [target] at is
    refine marked ?_
    have h0 := fresh _ _ sat
    rw [saw.acct adp, is] at h0
    unfold Chain.acctOrEmpty at h0
    rwa [get] at h0
  rcases either with run | run
  · rw [AdapterInit.plain_eq] at run
    exact kept plainAuthority.gate initPlain AdapterInit.plainSafe AdapterInit.plainBounded
      (fun _ _ _ _ => rfl) 0 (fun _ i => by exact Fin.fin_one_eq_zero i ▸ rfl)
      (fun _ x sat => (AdapterInit.accounts_of sat).tag) run (by decide)
  · rw [AdapterInit.quote_eq] at run
    exact kept quoteAuthority.gate initQuote AdapterInit.quoteSafe AdapterInit.quoteBounded
      (fun _ _ _ _ => rfl) 0 (fun _ i => by exact Fin.fin_one_eq_zero i ▸ rfl)
      (fun _ x sat => (AdapterInit.accounts_of sat).tag) run (by decide)

/-! ### One instruction -/

/-- One of the eight entries ran: it read the feed, wrote the adapter and called nothing. -/
theorem record_says {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Adapter.record c ms sg ix pid c' calls) :
    2 ≤ ix.size ∧ byteArrayRead ix 1 < 8 ∧ calls = [] ∧
    ∃ x r, Saw x c ms sg ix pid ∧
      FromFeed (decide (4 ≤ byteArrayRead ix 1)) x ⟨c.slot, c.unixTimestamp⟩ r ∧
      Wrote c c' pid
        [(x.key 0, (written (decide (4 ≤ byteArrayRead ix 1)) (x.acct 0).data r c.slot).words)] := by
  obtain ⟨two, h, member, row⟩ := record_row bounds ran
  have p := AdapterRecordProgram.recordProgram
  have entry : ∀ (quote : Bool) (format : UInt8) (read : Limits → Query (Fin 2) 2 Reading),
      Recorded h quote format read → (∀ x now r, Allowed quote format read x now r → FromFeed quote x now r) →
      decide (4 ≤ byteArrayRead ix 1) = quote → byteArrayRead ix 1 < 8 →
      2 ≤ ix.size ∧ byteArrayRead ix 1 < 8 ∧ calls = [] ∧
      ∃ x r, Saw x c ms sg ix pid ∧
        FromFeed (decide (4 ≤ byteArrayRead ix 1)) x ⟨c.slot, c.unixTimestamp⟩ r ∧
        Wrote c c' pid
          [(x.key 0, (written (decide (4 ≤ byteArrayRead ix 1)) (x.acct 0).data r c.slot).words)] := by
    intro quote format read sentence from_ side small
    obtain ⟨x, r, saw, allowed, noCalls, wrote⟩ := sentence c c' ms sg ix pid calls bounds row
    rw [side]
    exact ⟨two, small, noCalls, x, r, saw, from_ _ _ _ allowed, wrote⟩
  simp only [recordEntries, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact entry _ _ _ p.customBase (fun _ _ _ h => .inl h) (by rw [e]; rfl) (by rw [e]; decide)
  · exact entry _ _ _ p.pythBase (fun _ _ _ h => .inr (.inl h)) (by rw [e]; rfl) (by rw [e]; decide)
  · exact entry _ _ _ p.chainlinkBase (fun _ _ _ h => .inr (.inr (.inl h))) (by rw [e]; rfl) (by rw [e]; decide)
  · exact entry _ _ _ p.switchboardBase (fun _ _ _ h => .inr (.inr (.inr h))) (by rw [e]; rfl) (by rw [e]; decide)
  · exact entry _ _ _ p.customQuote (fun _ _ _ h => .inl h) (by rw [e]; rfl) (by rw [e]; decide)
  · exact entry _ _ _ p.pythQuote (fun _ _ _ h => .inr (.inl h)) (by rw [e]; rfl) (by rw [e]; decide)
  · exact entry _ _ _ p.chainlinkQuote (fun _ _ _ h => .inr (.inr (.inl h))) (by rw [e]; rfl) (by rw [e]; decide)
  · exact entry _ _ _ p.switchboardQuote (fun _ _ _ h => .inr (.inr (.inr h))) (by rw [e]; rfl) (by rw [e]; decide)

theorem everyRecordReadsTheFeed : EveryRecordReadsTheFeed :=
  fun _ _ _ _ _ _ _ bounds ran _ two => record_says bounds (ran_record bounds ran two)

theorem callsOnlyInCrank : CallsOnlyInCrank := by
  intro c c' ms sg ix pid calls bounds ran some_
  rcases (onlyThreeInstructions c c' ms sg ix pid calls bounds ran).2 with ⟨_, run⟩ | ⟨one, run⟩ | ⟨two, _⟩
  · exact absurd (init_quiet bounds run).1 some_
  · exact ⟨one, run⟩
  · exact absurd (record_says bounds (ran_record bounds ran two)).2.2.1 some_

/-- A successful instruction of the program leaves an adapter as it was, or was a record of it. -/
theorem one_instruction {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {calls : List CpiCall} {a : ChainAcct} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Adapter.dispatch c ms sg ix pid c' calls) (get : c.accts key = some a)
    (magic : byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_ADAPTER) :
    c'.accts key = some a ∨
      ∃ quote x r, Saw x c ms sg ix pid ∧ x.key 0 = key ∧ FromFeed quote x ⟨c.slot, c.unixTimestamp⟩ r ∧
        c'.accts key = some { a with data := afterWrites a (written quote a.data r c.slot).words } := by
  have found : c.acctOrEmpty key = a := by
    unfold Chain.acctOrEmpty
    rw [get]
  have marked : byteArrayReadU32 a.data 0 = MAGIC_ADAPTER := magic
  rcases (onlyThreeInstructions c c' ms sg ix pid calls bounds ran).2 with
    ⟨_, run⟩ | ⟨_, run⟩ | ⟨two, _⟩
  · refine .inl ((init_quiet bounds run).2 key a get ?_)
    rw [marked]
    decide
  · obtain ⟨x, u, made, saw, _, _, _, _, _, _, _, _, _, _, mktMagic, _, _, _, wrote⟩ :=
      AdapterCrankProgram.cranked c c' ms sg ix pid calls bounds run
    refine .inl (wrote.kept key a get (by simp) fun m => ?_)
    rw [List.mem_singleton] at m
    have : x.acct 1 = a := by rw [saw.acct 1, ← m, found]
    rw [this, show (0 : UInt64).toNat = 0 from rfl, marked] at mktMagic
    exact absurd mktMagic (by decide)
  · obtain ⟨_, _, _, x, r, saw, from_, wrote⟩ := record_says bounds (ran_record bounds ran two)
    by_cases target : x.key 0 = key
    · have acct : x.acct 0 = a := by rw [saw.acct 0, target, found]
      rw [acct] at wrote
      have after := wrote.written _ (List.mem_singleton.mpr rfl) a (target ▸ get)
      rw [target] at after
      exact .inr ⟨_, x, r, saw, target, from_, after⟩
    · exact .inl (wrote.kept key a get (by simpa using Ne.symm target))

/-! ### What the words of a record leave -/

/-- The bytes of an adapter that only Init writes. -/
def Fixed (i : Nat) : Prop := i < 296 ∨ (304 ≤ i ∧ i < 312) ∨ (432 ≤ i ∧ i < 472)

theorem settings_congr {a b : ByteArray} (h : ∀ i, Fixed i → byteArrayRead a i = byteArrayRead b i) :
    settings a = settings b := by
  have at_ : ∀ (o n : Nat), (o + n ≤ 296 ∨ (304 ≤ o ∧ o + n ≤ 312) ∨ (432 ≤ o ∧ o + n ≤ 472)) →
      ∀ k < n, byteArrayRead a (o + k) = byteArrayRead b (o + k) :=
    fun o n span k hk => h _ (by unfold Fixed; omega)
  have one : ∀ o : Nat, (o + 1 ≤ 296 ∨ (304 ≤ o ∧ o + 1 ≤ 312) ∨ (432 ≤ o ∧ o + 1 ≤ 472)) →
      byteArrayRead a o = byteArrayRead b o := fun o span => at_ o 1 span 0 (by decide)
  dsimp only [settings, Percolator.Oracle.Rec.Adapter.readBytes]
  congr 1 <;> first
    | (refine one _ ?_; decide)
    | (refine byteArrayReadU16_congr (at_ _ 2 ?_); decide)
    | (refine byteArrayReadU32_congr (at_ _ 4 ?_); decide)
    | (refine byteArrayReadU64_congr (at_ _ 8 ?_); decide)
    | (refine byteArrayReadPubkey_congr (at_ _ 32 ?_); decide)

theorem settings_word {d : ByteArray} {off : Nat} {v : UInt64} (long : d.size = 472)
    (changing : off = 296 ∨ (312 ≤ off ∧ off + 8 ≤ 432)) :
    settings (patch d off (u64ToLeBytes v)) = settings d := by
  refine settings_congr fun i fixed => ?_
  unfold Fixed at fixed
  have inside : i < d.size := by omega
  have old : byteArrayRead d i = d[i] := by simp [byteArrayRead, inside]
  rw [HandlerContract.patch_byte inside, old]
  split
  · have eight : (u64ToLeBytes v).length = 8 := rfl
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · rfl

/-- A record leaves the size, the magic number and the settings. -/
theorem record_keeps {a : ChainAcct} {quote : Bool} {r : Reading} {slot : UInt64}
    (size : a.data.size = Rec.Adapter.size.toNat) :
    let data := afterWrites a (written quote a.data r slot).words
    data.size = a.data.size ∧ byteArrayReadU32 data 0 = byteArrayReadU32 a.data 0 ∧
      settings data = settings a.data := by
  intro data
  have size' : a.data.size = 472 := size
  have word : ∀ (d : ByteArray) (off : Nat) (v : UInt64), d.size = 472 → 296 ≤ off → off + 8 ≤ 432 →
      off = 296 ∨ 312 ≤ off →
      (patch d off (u64ToLeBytes v)).size = 472 ∧
      byteArrayReadU32 (patch d off (u64ToLeBytes v)) 0 = byteArrayReadU32 d 0 ∧
      settings (patch d off (u64ToLeBytes v)) = settings d := by
    intro d off v long low high which
    refine ⟨by simp only [HandlerContract.patch_size]; exact long, ?_,
      settings_word long (by omega)⟩
    rw [byteArrayReadU32_eq_u64_toUInt32, byteArrayReadU32_eq_u64_toUInt32 d,
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by omega) (by omega)]
  have shape : ∀ (ws : Contract.Words) (db : AccountDb) (k : Pubkey),
      (∀ w ∈ ws, w.1.toNat = 296 ∨ (312 ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ 432)) → (db k).data.size = 472 →
      (((Contract.words k ws).apply db k).data).size = 472 ∧
      byteArrayReadU32 ((Contract.words k ws).apply db k).data 0 = byteArrayReadU32 (db k).data 0 ∧
      settings ((Contract.words k ws).apply db k).data = settings (db k).data := by
    intro ws db k all long
    induction ws generalizing db with
    | nil => exact ⟨long, rfl, rfl⟩
    | cons w rest ih =>
      have here := all w (List.mem_cons_self ..)
      obtain ⟨s1, m1, k1⟩ := word (db k).data w.1.toNat w.2 long (by omega) (by omega) (by omega)
      let db' : AccountDb := (Contract.store k w.1.toNat (u64ToLeBytes w.2)).apply db
      have at_ : (db' k).data = patch (db k).data w.1.toNat (u64ToLeBytes w.2) := by
        simp only [db', Contract.apply, ↓reduceIte]
      obtain ⟨s2, m2, k2⟩ := ih db' (fun w' h => all w' (List.mem_cons_of_mem _ h)) (at_ ▸ s1)
      rw [at_] at m2 k2
      exact ⟨s2, m2.trans m1, k2.trans k1⟩
  have all : ∀ w ∈ (written quote a.data r slot).words,
      w.1.toNat = 296 ∨ (312 ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ 432) := by
    cases quote
    all_goals
      simp [written, Writes.put, Writes.nil, sideAt, Rec.Adapter.baseSeenOff, Rec.Adapter.quoteSeenOff,
          Rec.Adapter.averageOff,
        Rec.Adapter.movedAtOff, SideOff.seen, SideOff.live, SideOff.id, SideOff.price, SideOff.conf, SideOff.time,
        SideOff.lookedAt, Rec.Adapter.averageOff]
  obtain ⟨s, m, k⟩ := shape _ (fun _ => a) Pubkey.zero all size'
  exact ⟨s.trans size'.symm, m, k⟩

/-! ### Every history -/

/-- An adapter of `pid` at `key` whose settings are `s`. -/
def Kept (pid key : Pubkey) (s : Percolator.Oracle.Rec.Adapter) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Rec.Adapter.size.toNat ∧ a.lamports ≠ 0 ∧
    byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_ADAPTER ∧ settings a.data = s

theorem acct_data {key : Pubkey} {c : Chain} {a : ChainAcct}
    (get : c.accts key = some a) : (c.acctOrEmpty key).data = a.data := by
  unfold Chain.acctOrEmpty
  rw [get]

theorem entry_kept {d : Deployment} (entry : d.entrypoint = Adapter.dispatch) {c c' : Chain} {e : TxEntry}
    {key : Pubkey} {s : Percolator.Oracle.Rec.Adapter} (step : EntryStep d c e c') (before : Kept d.progId key s c) :
    Kept d.progId key s c' := by
  obtain ⟨a, get, own, size, lam, magic, same⟩ := before
  cases e with
  | ours ms sg ix calls =>
    obtain ⟨bounds, ran⟩ := step.ranCalling
    rw [entry] at ran
    rcases one_instruction bounds ran get magic with h | ⟨quote, x, r, _, _, _, after⟩
    · exact ⟨a, h, own, size, lam, magic, same⟩
    · obtain ⟨sized, magic', settings'⟩ := record_keeps (quote := quote) (r := r) (slot := c.slot) size
      exact ⟨_, after, own, sized.trans size, lam, magic'.trans magic, settings'.trans same⟩
  | other p =>
    cases step with
    | other notOurs rules _ =>
      obtain ⟨lam', more, get'⟩ := rules.ownerRule key a get (by
        rw [own]
        exact fun h => notOurs h.symm)
      refine ⟨_, get', own, size, fun z => lam (UInt64.toNat_inj.mp ?_), magic, same⟩
      change lam' = 0 at z
      rw [z] at more
      exact Nat.le_zero.mp more

theorem history_kept {d : Deployment} (entry : d.entrypoint = Adapter.dispatch) {c c' : Chain}
    {history : List TxEntry} {key : Pubkey} {s : Percolator.Oracle.Rec.Adapter}
    (run : HistoryPath (EntryStep d) c history c') : Kept d.progId key s c → Kept d.progId key s c' := by
  induction run with
  | nil _ => exact id
  | entry step _ ih => exact fun h => ih (entry_kept entry step h)
  | reap _ ih =>
    intro ⟨a, get, own, size, lam, rest⟩
    exact ih ⟨a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, size, lam, rest⟩
  | time _ accts _ ih =>
    intro ⟨a, get, rest⟩
    exact ih ⟨a, accts ▸ get, rest⟩

theorem settingsFixed : SettingsFixed := by
  intro d entry c c' history key run ⟨a, get, own, size, lam, magic⟩
  obtain ⟨b, get', own', size', lam', magic', same⟩ :=
    history_kept entry run ⟨a, get, own, size, lam, magic, rfl⟩
  refine ⟨⟨b, get', own', size', lam', magic'⟩, ?_⟩
  rw [acct_data get, acct_data get']
  exact same

/-- What holds of one entry and of the account lamport-free steps, holds of the history. -/
theorem fromStartOr {α : Type} (held : ByteArray → α) (made : Chain → TxEntry → Chain → Prop)
    {d : Deployment} (entry : d.entrypoint = Adapter.dispatch) {key : Pubkey}
    (one : ∀ s e s', EntryStep d s e s' → IsAdapter d.progId key s →
      held (s'.acctOrEmpty key).data = held (s.acctOrEmpty key).data ∨ made s e s')
    {c c' : Chain} {history : List TxEntry} (run : HistoryPath (EntryStep d) c history c') :
    IsAdapter d.progId key c → FromStartOr held made d key c history c' := by
  induction run with
  | nil _ => exact fun _ => .inl rfl
  | @entry c m c'' e es step rest ih =>
    intro start
    obtain ⟨a, get, own, size, lam, magic⟩ := start
    obtain ⟨b, get', own', size', lam', magic', _⟩ := entry_kept entry step ⟨a, get, own, size, lam, magic, rfl⟩
    rcases ih ⟨b, get', own', size', lam', magic'⟩ with
      same | ⟨before, e', after, s, s', is, first, at_, last, did, left⟩
    · rcases one c e m step ⟨a, get, own, size, lam, magic⟩ with kept | did
      · exact .inl (same.trans kept)
      · exact .inr ⟨[], e, es, c, m, rfl, .nil c, step, rest, did, same⟩
    · exact .inr ⟨e :: before, e', after, s, s', by rw [is]; rfl, .entry step first, at_, last, did, left⟩
  | @reap c c'' es rest ih =>
    intro ⟨a, get, own, size, lam, magic⟩
    have get' : (reapZeroLamportAccounts c).accts key = some a :=
      reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩
    have same : ((reapZeroLamportAccounts c).acctOrEmpty key).data = (c.acctOrEmpty key).data := by
      unfold Chain.acctOrEmpty
      rw [get, get']
    rcases ih ⟨a, get', own, size, lam, magic⟩ with kept | ⟨before, e, after, s, s', is, first, at_, last, did, left⟩
    · exact .inl (kept.trans (congrArg held same))
    · exact .inr ⟨before, e, after, s, s', is, .reap first, at_, last, did, left⟩
  | @time c m c'' es slot accts rest ih =>
    intro ⟨a, get, own, size, lam, magic⟩
    have same : (m.acctOrEmpty key).data = (c.acctOrEmpty key).data := by
      unfold Chain.acctOrEmpty
      rw [accts]
    rcases ih ⟨a, accts ▸ get, own, size, lam, magic⟩ with kept |
      ⟨before, e, after, s, s', is, first, at_, last, did, left⟩
    · exact .inl (kept.trans (congrArg held same))
    · exact .inr ⟨before, e, after, s, s', is, .time slot accts first, at_, last, did, left⟩

/-- One entry: what `held` reads stays, or the entry was a record of the feed of the side `quote`. -/
theorem one_held {α : Type} (held : ByteArray → α) (quote : Bool)
    (keeps : ∀ (a : ChainAcct) (r : Reading) (slot : UInt64) (q : Bool), a.data.size = Rec.Adapter.size.toNat →
      q ≠ quote → held (afterWrites a (written q a.data r slot).words) = held a.data)
    {d : Deployment} (entry : d.entrypoint = Adapter.dispatch) {key : Pubkey} (s : Chain) (e : TxEntry)
    (s' : Chain) (step : EntryStep d s e s') (before : IsAdapter d.progId key s) :
    held (s'.acctOrEmpty key).data = held (s.acctOrEmpty key).data ∨ RecordsTheFeed quote d key s e s' := by
  obtain ⟨a, get, own, size, lam, magic⟩ := before
  have old : (s.acctOrEmpty key).data = a.data := by
    unfold Chain.acctOrEmpty
    rw [get]
  have read : ∀ b : ChainAcct, s'.accts key = some b → (s'.acctOrEmpty key).data = b.data := by
    intro b h
    unfold Chain.acctOrEmpty
    rw [h]
  cases e with
  | ours ms sg ix calls =>
    obtain ⟨bounds, ran⟩ := step.ranCalling
    rw [entry] at ran
    rcases one_instruction bounds ran get magic with h | ⟨q, x, r, saw, target, from_, after⟩
    · exact .inl (by rw [old, read a h])
    · by_cases side : q = quote
      · subst side
        refine .inr ⟨ms, sg, ix, calls, x, r, rfl, saw, target, from_, ?_⟩
        rw [old, read _ after]
        exact (AdapterCrankProgram.sidesStored q a r s.slot size).1
      · exact .inl (by rw [old, read _ after]; exact keeps a r s.slot q size side)
  | other p =>
    cases step with
    | other notOurs rules _ =>
      obtain ⟨lam', _, get'⟩ := rules.ownerRule key a get (by
        rw [own]
        exact fun h => notOurs h.symm)
      exact .inl (by rw [old, read _ get'])

theorem sidesComeFromTheFeed : SidesComeFromTheFeed := by
  intro d entry c c' history key quote run start
  refine fromStartOr _ _ entry (one_held _ quote (fun a r slot q size other => ?_) entry) run start
  have flip : quote = !q := by cases q <;> cases quote <;> simp_all
  rw [flip]
  exact (AdapterCrankProgram.sidesStored q a r slot size).2

/-- A quote record leaves the average. -/
theorem quote_keeps_average {a : ChainAcct} {r : Reading} {slot : UInt64} (size : a.data.size =
    Rec.Adapter.size.toNat) :
    wordAt (afterWrites a (written true a.data r slot).words) Rec.Adapter.averageOff =
        wordAt a.data Rec.Adapter.averageOff := by
  have keep : ∀ (v : UInt64) (ws : Contract.Words) (db : AccountDb) (k : Pubkey),
      (∀ w ∈ ws, (w.1.toNat = 296 ∧ w.2 = v) ∨ (312 ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ 432)) →
      (db k).data.size = 472 → byteArrayReadU64 (db k).data 296 = v →
      byteArrayReadU64 ((Contract.words k ws).apply db k).data 296 = v := by
    intro v ws db k all long is
    induction ws generalizing db with
    | nil => exact is
    | cons w rest ih =>
      let db' : AccountDb := (Contract.store k w.1.toNat (u64ToLeBytes w.2)).apply db
      have at_ : (db' k).data = patch (db k).data w.1.toNat (u64ToLeBytes w.2) := by
        simp only [db', Contract.apply, ↓reduceIte]
      refine ih db' (fun w' h => all w' (List.mem_cons_of_mem _ h))
        (by rw [at_]; simp only [HandlerContract.patch_size]; exact long) ?_
      rw [at_]
      rcases all w (List.mem_cons_self ..) with ⟨off, value⟩ | ⟨low, high⟩
      · rw [off, value, Contract.byteArrayReadU64_patch_u64 (by omega)]
      · rw [LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by omega) (by omega), is]
  refine keep _ _ (fun _ => a) Pubkey.zero ?_ size rfl
  simp [written, Writes.put, Writes.nil, sideAt, Rec.Adapter.quoteSeenOff, Rec.Adapter.averageOff,
      Rec.Adapter.movedAtOff,
    SideOff.seen, SideOff.live, SideOff.id, SideOff.price, SideOff.conf, SideOff.time, SideOff.lookedAt,
        Rec.Adapter.averageOff,
    wordAt]

theorem averageComesFromTheFeed : AverageComesFromTheFeed := by
  intro d entry c c' history key run start
  refine fromStartOr _ _ entry (one_held _ false (fun a r slot q size other => ?_) entry) run start
  cases q
  · exact absurd rfl other
  · exact quote_keeps_average size

/-- A record leaves a side live only with the publication it had, or with the one just read. -/
theorem record_live (old : Side) (r : Reading) (slot : UInt64) (live : (record old r slot).live = true) :
    (old.live = true ∧ publication (record old r slot) = publication old) ∨
      (r.usable = true ∧ publication (record old r slot) = (r.id, r.price, r.conf, r.time)) := by
  unfold record at live ⊢
  split at live
  · exact nomatch live
  split at live
  · rename_i h1 h2
    rw [ite_eq_right h1, ite_eq_left h2]
    exact .inl ⟨live, rfl⟩
  split at live
  · rename_i h1 h2 h3
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    exact .inr ⟨h3, rfl⟩
  · exact nomatch live

theorem livePriceWasRecorded : LivePriceWasRecorded := by
  intro d entry c c' history key quote run
  induction run with
  | nil _ =>
    intro _ _ _ live
    exact .inl ⟨live, rfl⟩
  | @entry c m c'' e es step rest ih =>
    intro start old new live
    obtain ⟨a, get, own, size, lam, magic⟩ := start
    obtain ⟨b, get', own', size', lam', magic', _⟩ := entry_kept entry step ⟨a, get, own, size, lam, magic, rfl⟩
    rcases ih ⟨b, get', own', size', lam', magic'⟩ live with
      ⟨was, same⟩ | ⟨before, e', after, s, s', is, first, at_, last, did⟩
    · rcases one_held (fun data => sideOf data (sideAt quote)) quote (fun a r slot q size other => by
        have flip : quote = !q := by cases q <;> cases quote <;> simp_all
        rw [flip]
        exact (AdapterCrankProgram.sidesStored q a r slot size).2)
        entry c e m step ⟨a, get, own, size, lam, magic⟩ with
        kept | ⟨ms, sg, ix, calls, x, r, is, saw, target, from_, new_side⟩
      · change sideOf (m.acctOrEmpty key).data (sideAt quote) = old at kept
        exact .inl ⟨kept ▸ was, same.trans (congrArg publication kept)⟩
      · rw [new_side] at was same
        rcases record_live _ _ _ was with ⟨had, as_⟩ | ⟨usable, as_⟩
        · exact .inl ⟨had, same.trans as_⟩
        · exact .inr ⟨[], e, es, c, m, rfl, .nil c, step, rest,
            ms, sg, ix, calls, x, r, is, saw, target, from_, usable, same.trans as_⟩
    · exact .inr ⟨e :: before, e', after, s, s', by rw [is]; rfl, .entry step first, at_, last, did⟩
  | @reap c c'' es rest ih =>
    intro ⟨a, get, own, size, lam, magic⟩ old new live
    have get' : (reapZeroLamportAccounts c).accts key = some a :=
      reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩
    have same : (reapZeroLamportAccounts c).acctOrEmpty key = c.acctOrEmpty key := by
      unfold Chain.acctOrEmpty
      rw [get, get']
    have at_ := ih ⟨a, get', own, size, lam, magic⟩
    rw [same] at at_
    rcases at_ live with kept | ⟨before, e, after, s, s', is, first, at_, last, did⟩
    · exact .inl kept
    · exact .inr ⟨before, e, after, s, s', is, .reap first, at_, last, did⟩
  | @time c m c'' es slot accts rest ih =>
    intro ⟨a, get, own, size, lam, magic⟩ old new live
    have same : m.acctOrEmpty key = c.acctOrEmpty key := by
      unfold Chain.acctOrEmpty
      rw [accts]
    have at_ := ih ⟨a, accts ▸ get, own, size, lam, magic⟩
    rw [same] at at_
    rcases at_ live with kept | ⟨before, e, after, s, s', is, first, at_, last, did⟩
    · exact .inl kept
    · exact .inr ⟨before, e, after, s, s', is, .time slot accts first, at_, last, did⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterHistory."

end Percolator.Oracles.Proofs.AdapterHistory
