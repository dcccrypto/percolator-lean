import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.HandlerCpiValidate
import Percolator.Oracles.Audit.EwmaLatch
import LeanSVM.Verify.DslSubWordAndSize
import Percolator.Oracles.Proofs.EwmaCrankProgram
import Percolator.Oracles.Proofs.EwmaInit
import Percolator.Oracles.Proofs.EwmaSettle

/-!
# Percolator.Oracles.Proofs.EwmaLatch

From the sentences about one crank and one settlement to every history.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaLatch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle HandlerContract
open Percolator.Oracles.Audit.EwmaLatch
open LeanSVM.Verify.DslSubWordAndSize (patchWordU8 putU8_read_other_byte byteArrayReadU16_congr byteArrayReadU32_congr
  byteArrayReadU64_congr byteArrayReadPubkey_congr)
open Percolator.Oracles.Audit.EwmaCrankProgram (Cranked CrankOfKind)

theorem patched_magic (w : UInt64) (st : UInt8) : (patchStateWord0 w st).toUInt32 = w.toUInt32 := by
  have mask : ∀ i < 32, (0xFFFFFF00FFFFFFFF : UInt64).toBitVec.getLsbD i = true := by decide
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h64 : i < 64 := by omega
  unfold patchStateWord0
  have ones : (4294967295#32 : BitVec 32)[i] = true := by
    have all : ∀ j < 32, (4294967295#32 : BitVec 32).getLsbD j = true := by decide
    simpa [BitVec.getLsbD_eq_getElem hi] using all i hi
  simp [UInt64.toBitVec_shiftLeft, hi, h64, ones]

theorem patched_state (w : UInt64) (st : UInt8) : (patchStateWord0 w st >>> 32).toUInt8 = st := by
  have mask : ∀ i < 8, (0xFFFFFF00FFFFFFFF : UInt64).toBitVec.getLsbD (32 + i) = false := by decide
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : 32 + i < 64 := by omega
  unfold patchStateWord0
  have zero : (18446742978492891135#64 : BitVec 64)[32 + i] = false := by
    simpa [BitVec.getLsbD_eq_getElem h1] using mask i hi
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, hi, h1, zero]

/-- The four words of a crank leave the size, the magic number and the settle price, and set the
state byte. -/
theorem crank_words {a : ChainAcct} {slot mark live : UInt64} {st : UInt8}
    (size : a.data.size = Rec.Oracle.size.toNat) :
    let data := afterWrites a (Writes.nil
      |>.put Rec.Oracle.lastCrankSlotOff slot |>.put Rec.Oracle.ewmaPriceOff mark
      |>.put Rec.Oracle.lastLivePriceOff live
      |>.put 0 (patchStateWord0 (byteArrayReadU64 a.data 0) st)).words
    data.size = a.data.size ∧
    byteArrayReadU32 data 0 = byteArrayReadU32 a.data 0 ∧
    byteArrayRead data 4 = st ∧
    byteArrayReadU64 data Rec.Oracle.settledPriceOff.toNat =
        byteArrayReadU64 a.data Rec.Oracle.settledPriceOff.toNat := by
  intro data
  have shape : data =
      patch (patch (patch (patch a.data 0 (u64ToLeBytes (patchStateWord0 (byteArrayReadU64 a.data 0) st)))
        368 (u64ToLeBytes live)) 336 (u64ToLeBytes mark)) 352 (u64ToLeBytes slot) := by
    simp only [data, afterWrites, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
    rfl
  have size' : a.data.size = 416 := size
  have word : byteArrayReadU64 data 0 = patchStateWord0 (byteArrayReadU64 a.data 0) st := by
    rw [shape, LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
        (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
        (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
        (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      Contract.byteArrayReadU64_patch_u64 (by omega)]
  refine ⟨by rw [shape]; simp only [HandlerContract.patch_size], ?_, ?_, ?_⟩
  · rw [byteArrayReadU32_eq_u64_toUInt32, byteArrayReadU32_eq_u64_toUInt32 a.data, word, patched_magic]
  · have keep : ∀ (d : ByteArray) (off : Nat) (v : UInt64), 4 < off → 4 < d.size →
        byteArrayRead (patch d off (u64ToLeBytes v)) 4 = byteArrayRead d 4 := by
      intro d off v far long
      rw [HandlerContract.patch_byte long, ite_eq_right (by omega)]
      simp [byteArrayRead, long]
    rw [shape, keep _ 352 _ (by omega) (by (try simp only [HandlerContract.patch_size]); omega),
      keep _ 336 _ (by omega) (by (try simp only [HandlerContract.patch_size]); omega),
      keep _ 368 _ (by omega) (by (try simp only [HandlerContract.patch_size]); omega),
      HandlerContract.patch_byte (by omega), ite_eq_left (by omega)]
    exact patched_state _ _
  · change byteArrayReadU64 data 344 = byteArrayReadU64 a.data 344
    rw [shape, LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
        (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
        (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
        (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
        (by (try simp only [HandlerContract.patch_size]); omega) (by omega)]

/-! ### What the writes of a crank and a settlement leave -/

/-- The bytes of an oracle that only Init writes. -/
def Fixed (i : Nat) : Prop := i < 416 ∧ i ≠ 4 ∧ ¬ (336 ≤ i ∧ i < 360) ∧ (i < 368 ∨ 376 ≤ i)

theorem settings_congr {a b : ByteArray} (h : ∀ i, Fixed i → byteArrayRead a i = byteArrayRead b i) :
    settings a = settings b := by
  have at_ : ∀ (o n : Nat), (o + n ≤ 4 ∨ (5 ≤ o ∧ o + n ≤ 336) ∨ (360 ≤ o ∧ o + n ≤ 368) ∨ (376 ≤ o ∧ o + n ≤ 416)) →
      ∀ k < n, byteArrayRead a (o + k) = byteArrayRead b (o + k) :=
    fun o n span k hk => h _ (by unfold Fixed; omega)
  have one : ∀ o : Nat, (o + 1 ≤ 4 ∨ (5 ≤ o ∧ o + 1 ≤ 336) ∨ (360 ≤ o ∧ o + 1 ≤ 368) ∨ (376 ≤ o ∧ o + 1 ≤ 416)) →
      byteArrayRead a o = byteArrayRead b o := fun o span => at_ o 1 span 0 (by decide)
  dsimp only [settings, Percolator.EwmaOracle.Rec.Oracle.readBytes]
  congr 1 <;> first
    | (refine one _ ?_; decide)
    | (refine byteArrayReadU16_congr (at_ _ 2 ?_); decide)
    | (refine byteArrayReadU32_congr (at_ _ 4 ?_); decide)
    | (refine byteArrayReadU64_congr (at_ _ 8 ?_); decide)
    | (refine byteArrayReadPubkey_congr (at_ _ 32 ?_); decide)

theorem settings_word {d : ByteArray} {off : Nat} {v : UInt64} (long : d.size = 416)
    (changing : off = 336 ∨ off = 344 ∨ off = 352 ∨ off = 368) :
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

theorem settings_state {d : ByteArray} {st : UInt8} (long : d.size = 416) :
    settings (patch d 0 (u64ToLeBytes (patchStateWord0 (byteArrayReadU64 d 0) st))) = settings d := by
  refine settings_congr fun i fixed => ?_
  have same : patchStateWord0 (byteArrayReadU64 d 0) st = patchWordU8 (byteArrayReadU64 d 0) (UInt64.ofNat 4) st := by
    unfold patchStateWord0 patchWordU8
    rfl
  rw [same]
  exact putU8_read_other_byte d 0 4 st (by omega) (by decide) (by simpa using fixed.2.1)

theorem crank_settings {a : ChainAcct} {slot mark live : UInt64} {st : UInt8}
    (size : a.data.size = Rec.Oracle.size.toNat) :
    settings (afterWrites a (Writes.nil
      |>.put Rec.Oracle.lastCrankSlotOff slot |>.put Rec.Oracle.ewmaPriceOff mark
      |>.put Rec.Oracle.lastLivePriceOff live
      |>.put 0 (patchStateWord0 (byteArrayReadU64 a.data 0) st)).words) = settings a.data := by
  have shape : afterWrites a (Writes.nil
      |>.put Rec.Oracle.lastCrankSlotOff slot |>.put Rec.Oracle.ewmaPriceOff mark
      |>.put Rec.Oracle.lastLivePriceOff live
      |>.put 0 (patchStateWord0 (byteArrayReadU64 a.data 0) st)).words =
      patch (patch (patch (patch a.data 0 (u64ToLeBytes (patchStateWord0 (byteArrayReadU64 a.data 0) st)))
        368 (u64ToLeBytes live)) 336 (u64ToLeBytes mark)) 352 (u64ToLeBytes slot) := by
    simp only [afterWrites, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
    rfl
  have size' : a.data.size = 416 := size
  rw [shape, settings_word (by simp only [HandlerContract.patch_size]; exact size') (by omega),
    settings_word (by simp only [HandlerContract.patch_size]; exact size') (by omega),
    settings_word (by simp only [HandlerContract.patch_size]; exact size') (by omega), settings_state size']

theorem settle_settings {a : ChainAcct} {price : UInt64} {st : UInt8} (size : a.data.size = Rec.Oracle.size.toNat) :
    let data := afterWrites a (Writes.nil
      |>.put Rec.Oracle.settledPriceOff price
      |>.put 0 (patchStateWord0 (byteArrayReadU64 a.data 0) st)).words
    data.size = a.data.size ∧ byteArrayReadU32 data 0 = byteArrayReadU32 a.data 0 ∧
        settings data = settings a.data := by
  intro data
  have shape : data = patch (patch a.data 0 (u64ToLeBytes (patchStateWord0 (byteArrayReadU64 a.data 0) st)))
      344 (u64ToLeBytes price) := by
    simp only [data, afterWrites, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
    rfl
  have size' : a.data.size = 416 := size
  have word : byteArrayReadU64 data 0 = patchStateWord0 (byteArrayReadU64 a.data 0) st := by
    rw [shape, LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
        (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      Contract.byteArrayReadU64_patch_u64 (by omega)]
  refine ⟨by rw [shape]; simp only [HandlerContract.patch_size], ?_, ?_⟩
  · rw [byteArrayReadU32_eq_u64_toUInt32, byteArrayReadU32_eq_u64_toUInt32 a.data, word, patched_magic]
  · rw [shape, settings_word (by simp only [HandlerContract.patch_size]; exact size') (by omega), settings_state size']

/-- One accepted instruction of the program, keeps the latch. -/
theorem ours {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {calls : List CpiCall} {price : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling dispatch c ms sg ix pid c' calls)
    (latched : Latched pid key price c) : Latched pid key price c' := by
  obtain ⟨a, get, own, size, lam, magic, live, settled⟩ := latched
  have found : c.acctOrEmpty key = a := by
    unfold Chain.acctOrEmpty
    rw [get]
  have opcode : c'.accts key = some a ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 := by
    have r := ran
    rw [EwmaCrankProgram.dispatch_eq] at r
    obtain ⟨_, h, member, row⟩ := RanCalling.row bounds r
    simp only [EwmaCrankProgram.rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨_, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · refine .inl (EwmaInit.keeps_marked bounds row get ?_)
      rw [show (0 : UInt64).toNat = 0 from rfl] at magic
      rw [magic]
      decide
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  rcases opcode with kept | one | two
  · exact ⟨a, kept, own, size, lam, magic, live, settled⟩
  · have crank : ∀ (kind st : UInt8) (quoted), CrankOfKind kind st quoted → byteArrayRead ix 1 = kind →
        (st = STATE_LIVE ∨ st = STATE_SETTLING) → Latched pid key price c' := by
      intro kind st quoted sentence is which
      obtain ⟨x, saw, rest⟩ := sentence c c' ms sg ix pid calls bounds ran one is
      obtain ⟨_, _, _, _, state, _, _, _, _, _, _, mktMagic, q, o, made, _, computed, _, _, wrote⟩ := rest
      unfold Audit.EwmaCrankProgram.written at wrote
      have notPassed : key ∉ [x.key 1] := by
        intro m
        rw [List.mem_singleton] at m
        have : x.acct 1 = a := by rw [saw.acct 1, ← m, found]
        rw [this] at mktMagic
        rw [show (0 : UInt64).toNat = 0 from rfl] at magic
        rw [show (0 : UInt64).toNat = 0 from rfl, magic] at mktMagic
        exact absurd mktMagic (by decide)
      by_cases target : x.key 0 = key
      · have acct : x.acct 0 = a := by rw [saw.acct 0, target, found]
        rw [acct] at state wrote
        have settling : st = STATE_SETTLING := which.resolve_left fun h => live (state.trans h)
        have after := wrote.written _ (List.mem_singleton.mpr rfl) (target ▸ notPassed) a (target ▸ get)
        rw [target] at after
        obtain ⟨sized, magic', state', settled'⟩ := crank_words (slot := c.slot) (mark := o.mark)
          (live := o.lastLive) (st := if o.done then STATE_TERMINATED else st) size
        refine ⟨_, after, own, sized.trans size, lam, magic'.trans magic, ?_, settled'.trans settled⟩
        refine fun h => absurd (state'.symm.trans h) ?_
        rw [settling]
        cases o.done <;> decide
      · refine ⟨a, wrote.kept key a get ?_ notPassed, own, size, lam, magic, live, settled⟩
        simpa using Ne.symm target
    rcases (EwmaCrankProgram.onlyKinds c c' ms sg ix pid calls bounds ran one).2 with k | k | k | k | k
    · exact crank _ _ _ EwmaCrankProgram.custom k (.inl rfl)
    · exact crank _ _ _ EwmaCrankProgram.pyth k (.inl rfl)
    · exact crank _ _ _ EwmaCrankProgram.chainlink k (.inl rfl)
    · exact crank _ _ _ EwmaCrankProgram.switchboard k (.inl rfl)
    · exact crank _ _ _ EwmaCrankProgram.settling k (.inr rfl)
  · have settle : ∀ (kind : UInt8) (quoted), Audit.EwmaSettle.SettleOfKind kind quoted →
        byteArrayRead ix 1 = kind → Latched pid key price c' := by
      intro kind quoted sentence is
      obtain ⟨x, q, saw, allowed, _, wrote⟩ := sentence c c' ms sg ix pid calls bounds ran two is
      have state := allowed.live
      have target : x.key 0 ≠ key := by
        intro m
        have acct : x.acct 0 = a := by rw [saw.acct 0, m, found]
        rw [acct] at state
        exact live state
      refine ⟨a, wrote.kept key a get ?_, own, size, lam, magic, live, settled⟩
      simpa using Ne.symm target
    rcases (EwmaSettle.onlyKinds c c' ms sg ix pid calls bounds ran two).2 with k | k | k | k
    · exact settle _ _ EwmaSettle.custom k
    · exact settle _ _ EwmaSettle.pyth k
    · exact settle _ _ EwmaSettle.chainlink k
    · exact settle _ _ EwmaSettle.switchboard k

/-- One accepted instruction of the program keeps an oracle and its settings. -/
theorem ours_settings {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {calls : List CpiCall} {a : ChainAcct} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling dispatch c ms sg ix pid c' calls) (get : c.accts key = some a) (_own : a.owner = pid)
    (size : a.data.size = Rec.Oracle.size.toNat) (magic : byteArrayReadU32 a.data (0 : UInt64).toNat =
        MAGIC_EWMA_ORACLE) :
    ∃ data, c'.accts key = some { a with data := data } ∧ data.size = a.data.size ∧
      byteArrayReadU32 data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧ settings data = settings a.data := by
  have found : c.acctOrEmpty key = a := by
    unfold Chain.acctOrEmpty
    rw [get]
  have unchanged : c'.accts key = some a → ∃ data, c'.accts key = some { a with data := data } ∧
      data.size = a.data.size ∧ byteArrayReadU32 data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧
      settings data = settings a.data := fun h => ⟨a.data, h, rfl, magic, rfl⟩
  have r := ran
  rw [EwmaCrankProgram.dispatch_eq] at r
  obtain ⟨_, h, member, row⟩ := RanCalling.row bounds r
  simp only [EwmaCrankProgram.rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨_, rfl⟩ | ⟨one, _⟩ | ⟨two, _⟩
  · refine unchanged (EwmaInit.keeps_marked bounds row get ?_)
    rw [show (0 : UInt64).toNat = 0 from rfl] at magic
    rw [magic]
    decide
  · have crank : ∀ (kind st : UInt8) (quoted), CrankOfKind kind st quoted → byteArrayRead ix 1 = kind →
        ∃ data, c'.accts key = some { a with data := data } ∧ data.size = a.data.size ∧
          byteArrayReadU32 data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧ settings data = settings a.data := by
      intro kind st quoted sentence is
      obtain ⟨x, saw, rest⟩ := sentence c c' ms sg ix pid calls bounds ran one is
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mktMagic, q, o, made, _, _, _, _, wrote⟩ := rest
      unfold Audit.EwmaCrankProgram.written at wrote
      have notPassed : key ∉ [x.key 1] := by
        intro m
        rw [List.mem_singleton] at m
        have : x.acct 1 = a := by rw [saw.acct 1, ← m, found]
        rw [this, show (0 : UInt64).toNat = 0 from rfl] at mktMagic
        rw [show (0 : UInt64).toNat = 0 from rfl] at magic
        rw [magic] at mktMagic
        exact absurd mktMagic (by decide)
      by_cases target : x.key 0 = key
      · have acct : x.acct 0 = a := by rw [saw.acct 0, target, found]
        rw [acct] at wrote
        have after := wrote.written _ (List.mem_singleton.mpr rfl) (target ▸ notPassed) a (target ▸ get)
        rw [target] at after
        obtain ⟨sized, magic', _, _⟩ := crank_words (slot := c.slot) (mark := o.mark)
          (live := o.lastLive) (st := if o.done then STATE_TERMINATED else st) size
        exact ⟨_, after, sized, magic'.trans magic, crank_settings size⟩
      · exact unchanged (wrote.kept key a get (by simpa using Ne.symm target) notPassed)
    rcases (EwmaCrankProgram.onlyKinds c c' ms sg ix pid calls bounds ran one).2 with k | k | k | k | k
    · exact crank _ _ _ EwmaCrankProgram.custom k
    · exact crank _ _ _ EwmaCrankProgram.pyth k
    · exact crank _ _ _ EwmaCrankProgram.chainlink k
    · exact crank _ _ _ EwmaCrankProgram.switchboard k
    · exact crank _ _ _ EwmaCrankProgram.settling k
  · have settle : ∀ (kind : UInt8) (quoted), Audit.EwmaSettle.SettleOfKind kind quoted →
        byteArrayRead ix 1 = kind →
        ∃ data, c'.accts key = some { a with data := data } ∧ data.size = a.data.size ∧
          byteArrayReadU32 data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧ settings data = settings a.data := by
      intro kind quoted sentence is
      obtain ⟨x, q, saw, allowed, _, wrote⟩ := sentence c c' ms sg ix pid calls bounds ran two is
      by_cases target : x.key 0 = key
      · have acct : x.acct 0 = a := by rw [saw.acct 0, target, found]
        rw [acct] at wrote
        have after := wrote.written _ (List.mem_singleton.mpr rfl) a (target ▸ get)
        rw [target] at after
        refine ⟨_, after, ?_⟩
        exact ⟨(settle_settings size).1, (settle_settings size).2.1.trans magic, (settle_settings size).2.2⟩
      · exact unchanged (wrote.kept key a get (by simpa using Ne.symm target))
    rcases (EwmaSettle.onlyKinds c c' ms sg ix pid calls bounds ran two).2 with k | k | k | k
    · exact settle _ _ EwmaSettle.custom k
    · exact settle _ _ EwmaSettle.pyth k
    · exact settle _ _ EwmaSettle.chainlink k
    · exact settle _ _ EwmaSettle.switchboard k

/-- One entry of a history keeps the latch. -/
theorem one_entry {d : Deployment} (entry : d.entrypoint = dispatch) {c c' : Chain} {e : TxEntry} {key : Pubkey}
    {price : UInt64} (step : EntryStep d c e c')
    (before : Latched d.progId key price c) : Latched d.progId key price c' := by
  cases e with
  | ours ms sg ix calls =>
    obtain ⟨bounds, ran⟩ := step.ranCalling
    rw [entry] at ran
    exact ours bounds ran before
  | other p =>
    cases step with
    | other notOurs rules _ =>
      obtain ⟨a, get, own, size, lam, rest⟩ := before
      obtain ⟨lam', more, get'⟩ := rules.ownerRule key a get (by
        rw [own]
        exact fun h => notOurs h.symm)
      refine ⟨_, get', own, size, fun z => lam (UInt64.toNat_inj.mp ?_), rest⟩
      change lam' = 0 at z
      rw [z] at more
      exact Nat.le_zero.mp more

theorem settlePriceIsFinal : SettlePriceIsFinal := by
  intro d entry c c' history key price run start
  induction run with
  | nil _ => exact start
  | entry step _ ih => exact ih (one_entry entry step start)
  | reap _ ih =>
    obtain ⟨a, get, own, size, lam, rest⟩ := start
    exact ih ⟨a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, size, lam, rest⟩
  | time _ accts _ ih =>
    obtain ⟨a, get, rest⟩ := start
    exact ih ⟨a, accts ▸ get, rest⟩

/-- An oracle of `pid` at `key` whose settings are `s`. -/
def Kept (pid key : Pubkey) (s : Percolator.EwmaOracle.Rec.Oracle) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Rec.Oracle.size.toNat ∧ a.lamports ≠ 0 ∧
    byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧ settings a.data = s

theorem entry_kept {d : Deployment} (entry : d.entrypoint = dispatch) {c c' : Chain} {e : TxEntry} {key : Pubkey}
    {s : Percolator.EwmaOracle.Rec.Oracle} (step : EntryStep d c e c') (before : Kept d.progId key s c) :
    Kept d.progId key s c' := by
  obtain ⟨a, get, own, size, lam, magic, same⟩ := before
  cases e with
  | ours ms sg ix calls =>
    obtain ⟨bounds, ran⟩ := step.ranCalling
    rw [entry] at ran
    obtain ⟨data, after, sized, magic', settings'⟩ := ours_settings bounds ran get own size magic
    exact ⟨_, after, own, sized.trans size, lam, magic', settings'.trans same⟩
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

theorem settingsFixed : SettingsFixed := by
  intro d entry c c' history key run ⟨a, get, own, size, lam, magic⟩
  have start : Kept d.progId key (settings a.data) c := ⟨a, get, own, size, lam, magic, rfl⟩
  have along : ∀ s, Kept d.progId key s c → Kept d.progId key s c' := by
    clear start get own size lam magic a
    intro s
    induction run with
    | nil _ => exact id
    | entry step _ ih => exact fun h => ih (entry_kept entry step h)
    | reap _ ih =>
      intro ⟨a, get, own, size, lam, rest⟩
      exact ih ⟨a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, size, lam, rest⟩
    | time _ accts _ ih =>
      intro ⟨a, get, rest⟩
      exact ih ⟨a, accts ▸ get, rest⟩
  obtain ⟨b, get', own', size', lam', magic', same⟩ := along _ start
  refine ⟨⟨b, get', own', size', lam', magic'⟩, ?_⟩
  unfold Chain.acctOrEmpty
  rw [get, get']
  exact same

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaLatch."

end Percolator.Oracles.Proofs.EwmaLatch
