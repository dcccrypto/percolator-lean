import Percolator.Core.SimpleOps

/-! Permissionless wind-down over the account database. No signature is needed. -/
namespace Percolator.Verify.WindDown
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open HandlerContract Core.Impl Query

def scope (pid k : Pubkey) : Scope := ⟨pid, [⟨k, true⟩], []⟩

private theorem age (now last limit : UInt64) :
    ((if now ≥ last then now - last else 0) > limit) ↔ last.toNat + limit.toNat < now.toNat := by
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
  split
  · rw [UInt64.toNat_sub_of_le _ _ ‹_›]
    omega
  · change limit.toNat < 0 ↔ _
    have h := mt UInt64.le_iff_toNat_le.mpr (show ¬last ≤ now from ‹¬now ≥ last›)
    omega

theorem allowed (x : Inputs (Fin 1)) (slot : UInt64) (fs : Contract.Words) (ev : DeclEvent) :
    startWindDownHandler.toUpdateEv.eval x slot = .ok (fs, ev) ↔
      1 ≤ x.ix.size ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = Market.size ∧
      (Market.readBytes (x.acct 0).data).magic = MAGIC_MARKET ∧
      (Market.readBytes (x.acct 0).data).status = STATUS_ACTIVE ∧
      (Market.readBytes (x.acct 0).data).lastOracleSlot.toNat +
        (Market.readBytes (x.acct 0).data).maxStaleness.toNat < slot.toNat ∧
      fs = [(Market.magicOff,
        (byteArrayReadU64 (x.acct 0).data 0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
          (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8)))] ∧
      ev = DeclEvent.silent := by
  rw [UpdateEv.eval_ok_iff]
  simp only [VerifiedHandlerEv.toUpdateEv, guardedRead_eval_ok_iff, startWindDownHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  constructor
  · rintro ⟨hIx, ⟨w0, last, limit⟩, ⟨⟨hSat, _⟩, hRead⟩, w0', hComp, rfl, rfl⟩
    svm_query_ok [Scalar.eval_ok_require] at hRead hComp
    obtain ⟨_, hSz, hSt, hTup⟩ := hRead
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hTup
    obtain ⟨hAge, hw0'⟩ := hComp
    subst hw0'
    exact ⟨hIx, hSat.writable rfl, hSat.owner, hSz, hSat.tag 0 MAGIC_MARKET rfl, hSt,
      (age slot _ _).mp hAge, rfl, rfl⟩
  · rintro ⟨hIx, hWr, hOwn, hSz, hMag, hSt, hAge, rfl, rfl⟩
    refine ⟨hIx, (byteArrayReadU64 (x.acct 0).data 0,
      byteArrayReadU64 (x.acct 0).data Market.lastOracleSlotOff.toNat,
      byteArrayReadU64 (x.acct 0).data Market.maxStalenessOff.toNat), ⟨⟨?_, fun _ => trivial⟩, ?_⟩, _, ?_, rfl, rfl⟩
    · exact
        { writable := fun _ => hWr
          signer   := fun h => by cases h
          owner    := hOwn
          minSize  := fun _ => by
            rw [hSz]
            exact UInt64.le_refl _
          magic    := fun _ _ h => by cases h
          tag      := fun off exp h => by
            simp only [marketSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact hMag }
    · svm_query_ok [Market.magicOff]
      exact ⟨trivial, hSz, hSt, rfl⟩
    · svm_query_ok [Scalar.eval_ok_require]
      exact (age slot _ _).mpr hAge

theorem bounded : startWindDownHandler.toUpdateEv.Bounded :=
  startWindDownHandler.bounded
    (fun p hp => by
      simp only [startWindDownHandler, List.mem_singleton] at hp
      subst hp
      decide)
    (fun x _ hSat _ => by
      have hM := hSat (0, marketSpec) (by simp [startWindDownHandler])
      have hFit (off : UInt64) (w : Nat) (hw : 0 < w) (h : off.toNat + w ≤ Market.size.toNat) :
          Query.Fits x 0 off w := hM.fits hw h
      simp only [startWindDownHandler]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨hFit Market.statusOff 1 (by decide) (by decide),
        fun _ _ => ⟨trivial, fun _ _ => ⟨hFit Market.magicOff 8 (by decide) (by decide),
          fun _ _ => ⟨hFit Market.lastOracleSlotOff 8 (by decide) (by decide),
            fun _ _ => ⟨hFit Market.maxStalenessOff 8 (by decide) (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩)

theorem layout : startWindDownHandler.toUpdateEv.Safe :=
  startWindDownHandler.safe (specT := marketSpec) (by simp [startWindDownHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [startWindDownHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hf
      rw [hf]
      dsimp only [marketSpec]
      decide)

theorem updateEv_enabled {ι α β : Type} {len : UInt64} {u : UpdateEv ι len α β} (safe : u.Safe)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (index : ι → Fin ms.length) (slot : UInt64) :
    let x := Query.inputs c ms sg ix pid index
    (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fs ev, u.eval x slot = .ok (fs, ev) := by
  dsimp only [UpdateEv.model, UpdateEv.evalWords]
  cases h : u.eval (Query.inputs c ms sg ix pid index) slot with
  | error e =>
    simp [Query.Update.contract, Contract.Enabled]
  | ok p =>
    obtain ⟨wr, own, fit⟩ := safe _ slot p.1 p.2 h
    constructor
    · intro _
      exact ⟨p.1, p.2, rfl⟩
    · intro _
      exact Contract.words_enabled wr own fit

private theorem word0_status_lo_hi (lo hi : UInt32) :
    let w : UInt64 := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    let w' : UInt64 :=
      (w &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
        (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8))
    w'.toUInt32 = lo ∧ (w' >>> 32).toUInt32 = (hi &&& 0xFFFFFF00) ||| STATUS_WINDDOWN.toUInt32 := by
  intro w w'
  constructor
  all_goals
    dsimp only [w', w, Market.statusOff, STATUS_WINDDOWN]
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hbj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
        j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨
        j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 := by omega
    rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp

private theorem u32_bytes_eq (b0 b1 b2 b3 : UInt8) :
    let u : UInt32 :=
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    u.toUInt8 = b0 ∧ (u >>> 8).toUInt8 = b1 ∧ (u >>> 16).toUInt8 = b2 ∧ (u >>> 24).toUInt8 = b3 := by
  intro u
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [u]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hbj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp

private theorem u32_mask0_bytes_eq (b0 b1 b2 b3 : UInt8) :
    let u : UInt32 :=
      ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) &&&
        0xFFFFFF00) ||| STATUS_WINDDOWN.toUInt32
    u.toUInt8 = STATUS_WINDDOWN ∧ (u >>> 8).toUInt8 = b1 ∧
      (u >>> 16).toUInt8 = b2 ∧ (u >>> 24).toUInt8 = b3 := by
  intro u
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [u, STATUS_WINDDOWN]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hbj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp

private theorem u64_toLeBytes_of_lo_hi (w : UInt64) :
    let lo := w.toUInt32
    let hi := (w >>> 32).toUInt32
    u64ToLeBytes w =
      [lo.toUInt8, (lo >>> 8).toUInt8, (lo >>> 16).toUInt8, (lo >>> 24).toUInt8,
       hi.toUInt8, (hi >>> 8).toUInt8, (hi >>> 16).toUInt8, (hi >>> 24).toUInt8] := by
  intro lo hi
  simp only [u64ToLeBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [lo, hi]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hbj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp

private theorem patch_word0_status_eq (d : ByteArray) :
    let w0' :=
      (byteArrayReadU64 d 0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
        (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8))
    patch d 0 (u64ToLeBytes w0') = patch d Market.statusOff.toNat [STATUS_WINDDOWN] := by
  intro w0'
  have ⟨hLo, hHi⟩ := word0_status_lo_hi (byteArrayReadU32 d 0) (byteArrayReadU32 d 4)
  have hLoB := u32_bytes_eq (byteArrayRead d 0) (byteArrayRead d 1) (byteArrayRead d 2) (byteArrayRead d 3)
  have hHiB := u32_mask0_bytes_eq (byteArrayRead d 4) (byteArrayRead d 5) (byteArrayRead d 6) (byteArrayRead d 7)
  have hBytes : u64ToLeBytes w0' =
      [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3,
       STATUS_WINDDOWN, byteArrayRead d 5, byteArrayRead d 6, byteArrayRead d 7] := by
    have hLo' : w0'.toUInt32 = byteArrayReadU32 d 0 := hLo
    have hHi' : (w0' >>> 32).toUInt32 = (byteArrayReadU32 d 4 &&& 0xFFFFFF00) ||| STATUS_WINDDOWN.toUInt32 := hHi
    rw [u64_toLeBytes_of_lo_hi w0', hLo', hHi']
    simp only [byteArrayReadU32, Nat.zero_add, hLoB.1, hLoB.2.1, hLoB.2.2.1, hLoB.2.2.2,
      hHiB.1, hHiB.2.1, hHiB.2.2.1, hHiB.2.2.2]
  rw [hBytes]
  have hSz1 : (patch d 0 [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3,
      STATUS_WINDDOWN, byteArrayRead d 5, byteArrayRead d 6, byteArrayRead d 7]).size = d.size :=
    patch_size ..
  have hSz2 : (patch d Market.statusOff.toNat [STATUS_WINDDOWN]).size = d.size := patch_size ..
  apply ByteArray.ext
  apply Array.ext
  · exact hSz1.trans hSz2.symm
  · intro i hi1 hi2
    have hi : i < d.size := hSz1 ▸ hi1
    have hEq1 : (patch d 0 [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3,
        STATUS_WINDDOWN, byteArrayRead d 5, byteArrayRead d 6, byteArrayRead d 7]).data[i]'hi1 =
        byteArrayRead (patch d 0 [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3,
        STATUS_WINDDOWN, byteArrayRead d 5, byteArrayRead d 6, byteArrayRead d 7]) i := by
      simp [byteArrayRead, hi]
      rfl
    have hEq2 : (patch d Market.statusOff.toNat [STATUS_WINDDOWN]).data[i]'hi2 =
        byteArrayRead (patch d Market.statusOff.toNat [STATUS_WINDDOWN]) i := by
      simp [byteArrayRead, hi]
      rfl
    rw [hEq1, hEq2, patch_byte hi, patch_byte hi]
    have hOff : Market.statusOff.toNat = 4 := rfl
    rw [hOff]
    by_cases hLt8 : i < 8
    · have hCase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [byteArrayRead, hi]
    · have hGe4 : 4 ≤ i := by omega
      have hNone1 : ([byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3,
          STATUS_WINDDOWN, byteArrayRead d 5, byteArrayRead d 6, byteArrayRead d 7])[i]? = none := by
        apply List.getElem?_eq_none
        simp only [List.length_cons, List.length_nil]
        omega
      have hNone2 : ([STATUS_WINDDOWN] : List UInt8)[i - 4]? = none := by
        apply List.getElem?_eq_none
        simp only [List.length_cons, List.length_nil]
        omega
      simp [hGe4, hNone1, hNone2]

abbrev args (c : Chain) (pid k : Pubkey) (ix : ByteArray) :=
  inputs c (scope pid k).metas [] ix pid (fun _ : Fin 1 => ⟨0, Nat.one_pos⟩)

abbrev contract (c : Chain) (pid k : Pubkey) (ix : ByteArray) :=
  startWindDownHandler.model (args c pid k ix) c.slot

abbrev enabled (c : Chain) (pid k : Pubkey) (ix : ByteArray) :=
  (contract c pid k ix).Enabled (fun _ _ => False) (scope pid k) c.acctOrEmpty

variable {c : Chain} {pid k : Pubkey} {a : ChainAcct}

theorem permissionless (ix : ByteArray) (hIx : 0 < ix.size)
    (ha : c.accts k = some a) (owner : a.owner = pid) (live : a.lamports ≠ 0)
    (size : a.data.size = Market.size.toNat) (magic : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat + (Market.readBytes a.data).maxStaleness.toNat <
      c.slot.toNat) :
    enabled c pid k ix ∧
      (contract c pid k ix).commit (scope pid k) c k =
        some { a with data := patch a.data Market.statusOff.toNat [STATUS_WINDDOWN] } := by
  have lookup : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
  have run : startWindDownHandler.toUpdateEv.eval (args c pid k ix) c.slot =
      .ok ([(Market.magicOff,
        (byteArrayReadU64 a.data 0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
          (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8)))], DeclEvent.silent) :=
    (allowed ..).mpr ⟨hIx, by simp [args, inputs, scope, metaIsWritable], by
      change (c.acctOrEmpty k).owner = pid ∧ _
      simp only [args, inputs, scope, List.getElem_cons_zero, lookup, owner, size, UInt64.ofNat_toNat,
        magic, active, stale]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩
  refine ⟨(updateEv_enabled layout _ _).mpr ⟨_, _, run⟩, ?_⟩
  unfold contract VerifiedHandlerEv.model UpdateEv.model UpdateEv.evalWords
  rw [run]
  have hNe0 : (a.lamports == 0) = false := beq_false_of_ne live
  simp only [args, inputs, scope, List.getElem_cons_zero, Query.Update.contract, Contract.commit,
    Contract.words, Contract.apply, metaIsWritable, List.any_cons, List.any_nil,
    beq_self_eq_true, Bool.and_true, Bool.or_false, ↓reduceIte, lookup, hNe0,
    Market.magicOff, UInt64.toNat_zero]
  rw [patch_word0_status_eq a.data]
  rfl

end Percolator.Verify.WindDown
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.WindDown."
