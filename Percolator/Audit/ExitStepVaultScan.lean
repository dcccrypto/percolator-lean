import Percolator.Audit.ExitStepQueueInstances

/-!
# Percolator.Audit.ExitStepVaultScan

The backward half of Vault Op 5's leg scan (`percolator-lean#350`): a scan that succeeds has checked every
active nonflat leg against its market, and has walked only full account records to reach it.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify Percolator.Vault.Proofs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedChainComposition SymExec
open LeanSVM.Verify.MathSpecs Percolator.Verify.PromiseCoreKernelFwd Percolator.Verify.PromiseCoreKernelFootprints

/-! ### 1. The accounts the scan walks -/

/-- No earlier account has the key of account `k`, so the runtime serializes it as a full record. -/
def PvFirst (ms : List TxAccMeta) (k : Nat) (hk : k < ms.length) : Prop :=
  ∀ i (hi : i < k), (ms[i]'(Nat.lt_trans hi hk)).key ≠ (ms[k]'hk).key

/-- A trailing account holds `market`, and each account from the first trailing one up to it is a first
    occurrence. These are the accounts Op 5's market search reads. -/
def PvWalk (ms : List TxAccMeta) (market : Pubkey) : Prop :=
  ∃ j, ∃ hj : j < ms.length, 5 ≤ j ∧ (ms[j]'hj).key = market ∧
    ∀ k (hk : k < ms.length), 5 ≤ k → k ≤ j → PvFirst ms k hk

/-- The leg checks of Op 5 on portfolio `pfl`: `PortfolioReady` with unclaimed PnL `pnl`, and a walk to the
    market of each active nonflat leg. -/
def PvLegs (c : Chain) (ms : List TxAccMeta) (pfl perc : Pubkey) (pnl : UInt64) : Prop :=
  PortfolioReady c ms pfl perc pnl ∧ ∀ i < 8, let L := legOf (c.acctOrEmpty pfl) i
    L.active ≠ 0 → L.side ≠ SIDE_FLAT → PvWalk ms L.market

private theorem findKeyIdx_none (k : Pubkey) (xs : List Pubkey) : findKeyIdx k xs = none ↔ k ∉ xs := by
  induction xs with
  | nil => simp [findKeyIdx]
  | cons x rest ih =>
    by_cases h : x = k
    · simp [findKeyIdx, h]
    · simp [findKeyIdx, h, ih, Ne.symm h]

private theorem isDup_first (c : Chain) (all : List TxAccMeta) (sg : List Pubkey) (ms : List TxAccMeta)
    (seen : List Pubkey) (j : Nat) (hj : j < ms.length) :
    ((txAccSpecsAux c all sg seen ms)[j]'(Nat.lt_of_lt_of_eq hj (txAccSpecsAux_length ..).symm)).isDup = false ↔
      (ms[j]'hj).key ∉ seen ∧ PvFirst ms j hj := by
  induction ms generalizing seen j with
  | nil => exact absurd hj (by simp)
  | cons m rest ih =>
    cases j with
    | zero =>
      have first : PvFirst (m :: rest) 0 hj := fun i hi => absurd hi (Nat.not_lt_zero i)
      simp only [txAccSpecsAux, List.getElem_cons_zero, first, and_true]
      rw [← List.mem_reverse, ← findKeyIdx_none]
      cases findKeyIdx m.key seen.reverse
      all_goals simp
    | succ j =>
      have hj' : j < rest.length := by simpa using hj
      simp only [txAccSpecsAux, List.getElem_cons_succ]
      rw [ih (m.key :: seen) j hj']
      simp only [List.mem_cons, not_or, PvFirst, List.getElem_cons_succ]
      constructor
      · rintro ⟨⟨ne, out⟩, first⟩
        refine ⟨out, fun i hi => ?_⟩
        cases i with
        | zero => exact Ne.symm ne
        | succ i => exact first i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨out, first⟩
        exact ⟨⟨Ne.symm (first 0 (Nat.succ_pos j)), out⟩, fun i hi => first (i + 1) (Nat.succ_lt_succ hi)⟩

section Slots

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The canonical bundle owns slot `k` exactly when account `k` is a first occurrence. -/
theorem canonical_nonDup (hB : AgaveTxBounds c ms sg ix) {k : Nat} (hk : k < ms.length) :
    (canonical hB pid).nonDup ⟨k, hk⟩ = true ↔ PvFirst ms k hk := by
  change (!((txAccSpecs c ms sg)[k]'_).isDup) = true ↔ _
  rw [Bool.not_eq_true']
  exact (isDup_first c ms sg ms [] k hk).trans (and_iff_right List.not_mem_nil)

/-- A passed marker check at any slot, on a state that differs on the stack only, is a first occurrence. -/
private theorem first_of_marker (hB : AgaveTxBounds c ms sg ix) {k : Nat} (hk : k < ms.length) {s : SvmState}
    (acc : MemStackOr (canonical hB pid).sPre s (fun _ => False))
    (marker : s.readU8 ((canonical hB pid).slotPtr k) = ABI.nonDupMarker) : PvFirst ms k hk := by
  let b := canonical hB pid
  have hk' : k < b.specs.length := (txAccSpecs_length ..).symm ▸ hk
  have above : STACK_MEM_HI.toNat ≤ (b.slotPtr k).toNat := by
    have e : (b.slotPtr k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs k :=
      b.validInput.accPtr_toNat (Nat.le_of_lt hk')
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  have eq : s.readU8 (b.slotPtr k) = b.sPre.readU8 (b.slotPtr k) :=
    DoStep.readU8_eq_of_mem_eq_outside acc fun h => h.elim (fun st => by omega) id
  have mark : b.sPre.mem (accPtr ACC_MEM_LO b.specs k) = ABI.nonDupMarker := eq.symm.trans marker
  have nd := nonDup_of_marker_on_validInput b.validInput hk' mark
  exact ((isDup_first c ms sg ms [] k hk).mp nd).2

private theorem pick (s : SvmState) (lp d x y : UInt64) :
    s.readU64 (d + if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then x else y) =
      if (Leg.read s lp).side = SIDE_LONG then s.readU64 (d + x) else s.readU64 (d + y) := by
  change s.readU64 (d + if ((Leg.read s lp).side == SIDE_LONG) = true then x else y) = _
  simp only [beq_iff_eq]
  exact apply_ite (fun o => s.readU64 (d + o)) _ _ _

private theorem effRaw_bind {β : Type} (J : UInt64 → SolanaM β) (a o r : UInt64) :
    (if (r == 0) = true then Pure.pure 0 >>= J
      else if o ≥ r then Pure.pure a >>= J else Math.mulDiv64Ceil a o r >>= J) = (effQtyCeil a o r >>= J) := by
  unfold effQtyCeil
  split
  · rfl
  split
  all_goals rfl

/-- The margin check of one leg: success bounds both computations and matches the cached margin. -/
private theorem margin_inv {s t : SvmState} {lp : Ptr} {M : Market} (v : SpanValid lp Leg.size)
    (side : (Leg.read s lp).side ≠ SIDE_FLAT) (room : StackRoom s 24)
    (h : (effQtyCeil (Leg.read s lp).rawBasis (oiOf (Leg.read s lp) M) (rawOf (Leg.read s lp) M) >>= fun e =>
      pvComputeMarginWithAdlFloor e (oiOf (Leg.read s lp) M) (rawOf (Leg.read s lp) M) M.markPrice M.mmBps
        M.minMm >>= fun r => loadU64 lp LegOff.cachedMm >>= fun mm =>
      SolanaM.require (mm == if (decide ((Leg.read s lp).rawBasis > 0) && decide (r < M.minMm)) = true then M.minMm
        else r) PErr.stalePortfolioLeg >>= fun _ => Pure.pure ()) s = .ok () t) :
    MarginReady (Leg.read s lp) M := by
  generalize hL : Leg.read s lp = L at side h
  obtain ⟨e, a, he, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨ve, se⟩ := effQtyCeil_spec (room.mono (by decide)) he
  have eq : e.toNat = effNat L M := by
    rw [ve, effNat]
    by_cases h : L.rawBasis = 0
    · simp [h]
      grind [UInt64.pos_iff_ne_zero]
    · rw [ite_eq_right (not_or.mpr ⟨side, h⟩)]
  have ra := se.1.room_after (need := 16) room
  obtain ⟨r, u, hr, h⟩ := (bind_ok_iff ..).mp h
  rw [pvMargin_eq] at hr
  obtain ⟨vr, st⟩ := computeMarginWithAdlFloor_spec ra hr
  have notional : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 := by
    rw [← eq]
    by_cases z : (e == 0) = true
    · rw [beq_iff_eq.mp z, UInt64.toNat_zero, Nat.zero_mul]
      decide
    unfold computeMarginWithAdlFloor at hr
    rw [ite_eq_right z] at hr
    obtain ⟨_, _, hq, _⟩ := (bind_ok_iff ..).mp hr
    rw [computeMarginReq, ite_eq_right z] at hq
    obtain ⟨q, _, hm, _⟩ := (bind_ok_iff ..).mp hq
    have vq := (mulDiv64Ceil_step (ra.mono (by decide)) hm).2.1
    exact vq ▸ q.toNat_lt
  have total : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (oiOf L M).toNat (rawOf L M).toNat < 2 ^ 64 := by
    rw [← eq]
    by_cases z : e.toNat = 0
    · simp [z, marginReqNat, adlDustNat]
    have lt := r.toNat_lt
    rw [vr, marginAdlFloorNat, ite_eq_right z] at lt
    exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt
  rw [bind_ok (rfl : loadU64 _ _ u = _)] at h
  have hc := beq_iff_eq.mp (bind_require_ok h).1
  have cp : u.readU64 (lp + LegOff.cachedMm) = L.cachedMm := by
    rw [← hL]
    exact (MemStackOr.trans_same se.2.1 st.2.1).readU64_outside v (off := LegOff.cachedMm) (by decide)
      (fun _ _ h => h)
  refine ⟨notional, total, ?_⟩
  rw [cp] at hc
  rw [hc]
  exact newMargin_toNat eq vr (by simp [side])

/-- A matched market passed the header, `entryK`, oracle and margin checks. -/
private theorem match_inv {s t : SvmState} {p lp key slot rem : UInt64} (v : SpanValid lp Leg.size)
    (side : (Leg.read s lp).side ≠ SIDE_FLAT) (room : StackRoom s 24) (pos : rem > 0)
    (nd : PercolatorVault.requireNonDup p s = .ok () s)
    (hit : decide (readPubkey s (AccountView.keyPtr p) = readPubkey s (lp + LegOff.market)) = true)
    (h : verifyLegMarketEntryKLoop p lp key slot rem 2 s = .ok () t) :
    readPubkey s (AccountView.ownerPtr p) = readPubkey s key ∧
      s.readU64 (p + ABI.accDataLenOffset) = MktOff.size ∧
      MarketReady slot (Leg.read s lp) (Market.read s (AccountView.dataPtr p)) := by
  rw [verifyLegMarketEntryKLoop, dite_eq_left pos, bind_ok nd,
    bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨hit.symm, rfl⟩), ite_eq_left rfl] at h
  obtain ⟨own, _, ho, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hv, e⟩ := (pubkeyEq_ok_iff ..).mp ho
  rw [hv, e] at h
  obtain ⟨own, h⟩ := bind_require_ok h
  rw [bind_ok (rfl : AccountView.dataLen p _ = _)] at h
  obtain ⟨len, h⟩ := bind_require_ok h
  rw [bind_ok (rfl : loadU32 _ _ _ = _)] at h
  obtain ⟨magic, h⟩ := bind_require_ok h
  rw [bind_ok (rfl : loadU8 _ _ _ = _), bind_ok (rfl : loadU64 _ _ _ = _),
    bind_ok (rfl : loadU64 _ _ _ = _), pick] at h
  obtain ⟨entry, h⟩ := bind_require_ok h
  rw [bind_ok (rfl : loadU64 _ _ _ = _), bind_ok (rfl : loadU8 _ _ _ = _)] at h
  let M := Market.read s (AccountView.dataPtr p)
  refine ⟨of_decide_eq_true own, beq_iff_eq.mp len, beq_iff_eq.mp magic, ?_⟩
  have entry : (Leg.read s lp).entryK = Specs.kSideOf M (Leg.read s lp).side := by
    simp only [Specs.kSideOf, beq_iff_eq]
    exact beq_iff_eq.mp entry
  refine ⟨entry, ?_⟩
  split at h
  case' isTrue hs =>
    obtain ⟨now, h⟩ := bind_require_ok h
    rw [bind_ok (rfl : loadU8 _ _ _ = _)] at h
    obtain ⟨post, h⟩ := bind_require_ok h
    have oracle : M.status = STATUS_ACTIVE → M.lastOracleSlot = slot := fun _ => beq_iff_eq.mp now
    have posted : M.lastOracleSlot = slot → (Leg.read s lp).postOracle = 1 := fun _ => beq_iff_eq.mp post
  case' isFalse hs =>
    rw [bind_ok (rfl : loadU8 _ _ _ = _)] at h
    obtain ⟨post, h⟩ := bind_require_ok h
    have oracle : M.status = STATUS_ACTIVE → M.lastOracleSlot = slot := fun a => absurd (beq_iff_eq.mpr a) hs
    have posted : M.lastOracleSlot = slot → (Leg.read s lp).postOracle = 1 := fun e => by
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at post
      exact post.elim (fun ne => absurd e ne) id
  all_goals
    refine ⟨oracle, posted, ?_⟩
    dsimp only at h
    repeat rw [bind_ok (rfl : loadU64 _ _ _ = _)] at h
    rw [pick, pick, effRaw_bind] at h
    exact margin_inv v side room h

/-- **The market search, backward.** From slot `i` a successful search walked first occurrences up to a slot
    holding the leg's market, and that market passed every check. -/
private theorem search_inv (hB : AgaveTxBounds c ms sg ix) (h5 : 5 ≤ ms.length)
    (f4 : SlotFacts (canonical hB pid) 4 (by omega)) {lp : Ptr} (v : SpanValid lp Leg.size) (n : Nat) :
    ∀ (i : Nat) (k cur : UInt64) (s t : SvmState), 5 ≤ i → k.toNat = n → n + i = ms.length →
      (0 < n → cur = (canonical hB pid).slotPtr i) → StackRoom s 24 →
      MemStackOr (canonical hB pid).sPre s (fun _ => False) → (Leg.read s lp).side ≠ SIDE_FLAT →
      verifyLegMarketEntryKLoop cur lp (AccountView.keyPtr ((canonical hB pid).slotPtr 4)) c.slot k 2 s =
        .ok () t →
      ∃ j, ∃ hj : j < ms.length, i ≤ j ∧ (ms[j]'hj).key = (Leg.read s lp).market ∧
        (∀ l (hl : l < ms.length), i ≤ l → l ≤ j → PvFirst ms l hl) ∧
        let a := c.acctOrEmpty (Leg.read s lp).market
        a.owner = (ms[4]'(by omega)).key ∧ a.data.size = Market.size.toNat ∧
          MarketReady c.slot (Leg.read s lp) (Market.readBytes a.data) := by
  induction n with
  | zero =>
    intro i k cur s t _ hk _ _ _ _ _ h
    rw [verifyLegMarketEntryKLoop, dite_eq_right (fun p => by
      have := UInt64.lt_iff_toNat_lt.mp p
      omega)] at h
    cases h
  | succ n ih =>
    intro i k cur s t lo hk count hcur room acc side h
    let b := canonical hB pid
    have hi : i < ms.length := by omega
    have pos : k > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      change 0 < k.toNat
      omega)
    rw [hcur (Nat.succ_pos n)] at h
    have body := h
    rw [verifyLegMarketEntryKLoop, dite_eq_left pos] at body
    obtain ⟨_, _, nd, _⟩ := (bind_ok_iff ..).mp body
    unfold PercolatorVault.requireNonDup at nd
    rw [bind_ok (rfl : rawLoadU8 _ _ = _)] at nd
    obtain ⟨marker, e⟩ := (require_ok_iff ..).mp nd
    have nodup : PercolatorVault.requireNonDup (b.slotPtr i) s = .ok () s := by
      unfold PercolatorVault.requireNonDup
      rw [bind_ok (rfl : rawLoadU8 _ _ = _)]
      exact (require_ok_iff ..).mpr ⟨marker, rfl⟩
    have first := first_of_marker hB hi acc (beq_iff_eq.mp marker)
    have f := slotFacts b hi ((canonical_nonDup hB hi).mpr first)
    have keyAt (j : Nat) (hj : j < ms.length) (g : SlotFacts b j hj) :
        readPubkey s (AccountView.keyPtr (b.slotPtr j)) = (ms[j]'hj).key :=
      (acc.readPubkey_outside (hdrSpan g) (off := ABI.accKeyOffset) (by decide) (fun _ _ h => h)).trans g.key
    by_cases matched : decide (readPubkey s (AccountView.keyPtr (b.slotPtr i)) =
        readPubkey s (lp + LegOff.market)) = true
    · have key : (ms[i]'hi).key = (Leg.read s lp).market := (keyAt i hi f).symm.trans (of_decide_eq_true matched)
      obtain ⟨own, len, ready⟩ := match_inv v side room pos nodup matched h
      have a : b.acct ⟨i, hi⟩ = c.acctOrEmpty (Leg.read s lp).market := congrArg c.acctOrEmpty key
      have size : (b.acct ⟨i, hi⟩).data.size = Market.size.toNat := by
        have e := ((acc.readU64_outside (hdrSpan f) (off := ABI.accDataLenOffset) (by decide)
          (fun _ _ h => h)).trans f.dataLen).symm.trans len
        have lt : (b.acct ⟨i, hi⟩).data.size < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 _ (List.getElem_mem hi))
        rw [← congrArg UInt64.toNat e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
      have fit := Nat.le_of_eq size.symm
      have m : Market.read s (AccountView.dataPtr (b.slotPtr i)) = Market.readBytes (b.acct ⟨i, hi⟩).data :=
        (Market.read_eq_of_memStackOr (f.spanValid fit) acc (fun _ _ h => h)).trans
          (f.readStruct (svm_codec Market) fit)
      refine ⟨i, hi, Nat.le_refl _, key, fun l hl h1 h2 => ?_, ?_, a ▸ size, a ▸ m ▸ ready⟩
      · obtain rfl : l = i := Nat.le_antisymm h2 h1
        exact first
      · rw [← a]
        exact (((acc.readPubkey_outside (hdrSpan f) (off := ABI.accOwnerOffset) (by decide)
          (fun _ _ h => h)).trans f.owner).symm.trans own).trans (keyAt 4 (by omega) f4)
    · rw [verifyLegMarketEntryKLoop, dite_eq_left pos, bind_ok nodup, bind_ok ((pubkeyEq_ok_iff ..).mpr
        ⟨(Bool.eq_false_iff.mpr matched).symm, rfl⟩), ite_eq_right (by decide)] at h
      obtain ⟨nxt, _, hn, h⟩ := (bind_ok_iff ..).mp h
      have run := (fwd_mktStart_of b hi f acc 1).run
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (run.symm.trans hn)
      have one : (1 : UInt64).toNat = 1 := rfl
      have next : (k - 1).toNat = n := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), one]
        omega
      obtain ⟨j, hj, le, key, firsts, rest⟩ := ih (i + 1) (k - 1) _ s t (by omega) next (by omega)
        (fun _ => rfl) room acc side h
      refine ⟨j, hj, by omega, key, fun l hl h1 h2 => ?_, rest⟩
      by_cases e : l = i
      · subst e
        exact first
      · exact firsts l hl (by omega) h2

/-- **The leg scan, backward.** A successful scan returns the unclaimed PnL of the active legs, and each active
    nonflat one passed `OpenLegReady` with a walk to its market. -/
theorem scan_inv (hB : AgaveTxBounds c ms sg ix) (h5 : 5 ≤ ms.length)
    (f4 : SlotFacts (canonical hB pid) 4 (by omega)) (nd3 : PvFirst ms 3 (by omega))
    (size : (c.acctOrEmpty (ms[3]'(by omega)).key).data.size = PflOff.size.toNat)
    {m : Ptr} {t u : SvmState} {pnl : UInt64}
    (acc : MemStackOr (canonical hB pid).sPre t (fun _ => False)) (top : t.stackSp = m)
    (ctx : CtxAt t m (if UInt64.ofNat ms.length - 5 > 0 then (canonical hB pid).slotPtr 5 else 0)
      (AccountView.keyPtr ((canonical hB pid).slotPtr 4)) (UInt64.ofNat ms.length - 5))
    (room : StackRoom t 200)
    (run : scanPvPflPosPnlLoop ((canonical hB pid).dataPtr 3) m c.slot 0 0 2 t = .ok pnl u) :
    PvLegs c ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl := by
  let b := canonical hB pid
  let a := c.acctOrEmpty (ms[3]'(by omega)).key
  let due (i : Nat) := if (legOf a i).active = 0 then 0 else (legOf a i).posPnl.toNat
  let k := UInt64.ofNat ms.length - 5
  have hi : m.toNat ≤ STACK_MEM_HI.toNat := top ▸ room.2
  have len : k.toNat + 5 = ms.length := by
    have v5 : (5 : UInt64).toNat = 5 := rfl
    have e : (UInt64.ofNat ms.length).toNat = ms.length :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hB.1 (by decide))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]
    omega
  have step (n : Nat) (s : SvmState) (i x : UInt64) (count : i.toNat + n = 8)
      (acc : MemStackOr b.sPre s (fun _ => False)) (le : s.stackSp.toNat ≤ m.toNat)
      (ctx : CtxAt s m (if k > 0 then b.slotPtr 5 else 0) (AccountView.keyPtr (b.slotPtr 4)) k)
      (space : StackRoom s (8 + n * 24))
      (run : scanPvPflPosPnlLoop (b.dataPtr 3) m c.slot i x 2 s = .ok pnl u) :
      pnl.toNat = x.toNat + ((List.range' i.toNat n).map due).sum ∧
        ∀ l, i.toNat ≤ l → l < i.toNat + n → (legOf a l).active ≠ 0 → (legOf a l).side ≠ SIDE_FLAT →
          OpenLegReady c ms (ms[4]'(by omega)).key (legOf a l) ∧ PvWalk ms (legOf a l).market := by
    induction n generalizing s i x with
    | zero =>
      rw [scanPvPflPosPnlLoop, dite_eq_right (fun h => absurd (UInt64.lt_iff_toNat_lt.mp h)
        (show ¬ i.toNat < 8 by omega))] at run
      obtain ⟨rfl, _⟩ := SvmStep.ok.inj run
      exact ⟨rfl, fun l h1 h2 => by omega⟩
    | succ n ih =>
      have ht : i.toNat < 8 := by omega
      have lt : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr ht
      have next : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (show i.toNat + 1 < 2 ^ 64 by omega)
      have slot : 3 < ms.length := by omega
      have fit : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨3, slot⟩).data.size := Nat.le_of_eq size.symm
      have nd : b.nonDup ⟨3, slot⟩ = true := (canonical_nonDup hB slot).mpr nd3
      let lp := legPtrAt (b.dataPtr 3) i
      let L := legOf a i.toNat
      have valid : SpanValid lp Leg.size := portfolioLayout.slot_spanValid
        (portfolioLayout.frame_of_spanValid ((slotFacts b slot nd).spanValid fit)) ht
      have view : Leg.read s lp = L := by
        have e := (portfolioLayout.readBytes_pre b (i := ⟨3, slot⟩) nd fit).2.1 i.toNat ht
        rw [UInt64.ofNat_toNat] at e
        exact (Leg.read_eq_of_memStackOr valid acc (fun _ _ h => h)).trans e.symm
      -- The rest of the scan, from any state this leg leaves.
      have rest (w : SvmState) (d : UInt64) (cost : StackCheck s w 24) (sum : d.toNat = x.toNat + due i.toNat)
          (here : L.active ≠ 0 → L.side ≠ SIDE_FLAT →
            OpenLegReady c ms (ms[4]'(by omega)).key L ∧ PvWalk ms L.market)
          (run : scanPvPflPosPnlLoop (b.dataPtr 3) m c.slot (i + 1) d 2 w = .ok pnl u) :
          pnl.toNat = x.toNat + ((List.range' i.toNat (n + 1)).map due).sum ∧
            ∀ l, i.toNat ≤ l → l < i.toNat + (n + 1) → (legOf a l).active ≠ 0 → (legOf a l).side ≠ SIDE_FLAT →
              OpenLegReady c ms (ms[4]'(by omega)).key (legOf a l) ∧ PvWalk ms (legOf a l).market := by
        obtain ⟨total, legs⟩ := ih w (i + 1) d (by omega)
          (acc.trans_same (cost.fr.to_memStackOr space.2)) (Nat.le_trans cost.fr.spLe le)
          (keepCtx cost le hi ctx) (cost.step.room_after (space.mono (by omega))) run
        refine ⟨?_, fun l h1 h2 => ?_⟩
        · rw [total, sum, next]
          simp only [List.range', List.map_cons, List.sum_cons, Nat.add_assoc]
        · by_cases e : l = i.toNat
          · exact e ▸ here
          · exact legs l (by omega) (by omega)
      rw [scanPvPflPosPnlLoop, dite_eq_left lt, bind_ok (rfl : loadU8 _ _ s = _)] at run
      by_cases act : L.active = 0
      · replace run := (congrFun (ite_eq_right (mt bne_iff_ne.mp (fun h => h ((congrArg Leg.active view).trans act))))
          s).symm.trans run
        exact rest s x (StackCheck.refl ..) (by simp [due, show (legOf a i.toNat).active = 0 from act])
          (fun h => absurd act h) run
      have value : due i.toNat = L.posPnl.toNat := ite_eq_right act
      have active := bne_iff_ne.mpr (show (Leg.read s lp).active ≠ 0 by simpa only [view] using act)
      replace run := (congrFun (ite_eq_left active) s).symm.trans run
      rw [bind_ok (rfl : loadU8 _ _ s = _)] at run
      have pay (w : SvmState) (cost : StackCheck s w 24)
          (here : L.active ≠ 0 → L.side ≠ SIDE_FLAT →
            OpenLegReady c ms (ms[4]'(by omega)).key L ∧ PvWalk ms L.market)
          (run : (loadU64 lp LegOff.posPnl >>= fun p => checkedAdd64 x p >>= fun d =>
            scanPvPflPosPnlLoop (b.dataPtr 3) m c.slot (i + 1) d 2) w = .ok pnl u) :
          pnl.toNat = x.toNat + ((List.range' i.toNat (n + 1)).map due).sum ∧
            ∀ l, i.toNat ≤ l → l < i.toNat + (n + 1) → (legOf a l).active ≠ 0 → (legOf a l).side ≠ SIDE_FLAT →
              OpenLegReady c ms (ms[4]'(by omega)).key (legOf a l) ∧ PvWalk ms (legOf a l).market := by
        have read : w.readU64 (lp + LegOff.posPnl) = L.posPnl := ((cost.fr.to_memStackOr space.2).readU64_outside
          valid (off := LegOff.posPnl) (by decide) (fun _ _ h => h)).trans (congrArg Leg.posPnl view)
        replace run : (checkedAdd64 x (w.readU64 (lp + LegOff.posPnl)) >>= fun d =>
          scanPvPflPosPnlLoop (b.dataPtr 3) m c.slot (i + 1) d 2) w = .ok pnl u := run
        rw [read] at run
        obtain ⟨d, _, add, tail⟩ := (bind_ok_iff ..).mp run
        obtain ⟨_, _, sum, rfl⟩ := (checkedAdd64_ok_iff ..).mp add
        exact rest _ d cost (value ▸ sum) here tail
      by_cases flat : (Leg.read s lp).side = SIDE_FLAT
      · replace run := (congrFun (ite_eq_right (fun h => bne_iff_ne.mp h flat)) s).symm.trans run
        exact pay s (StackCheck.refl ..) (fun _ nf => absurd (view ▸ flat) nf) run
      replace run := (congrFun (ite_eq_left (bne_iff_ne.mpr flat)) s).symm.trans run
      rw [bind_ok (rfl : loadU64 _ _ s = _)] at run
      obtain ⟨fresh, run⟩ := bind_require_ok run
      replace run := (bind_ok (rfl : loadU8 _ _ s = _)).symm.trans run
      obtain ⟨solvent, run⟩ := bind_require_ok run
      repeat rw [bind_ok (rfl : loadU64 _ _ s = _)] at run
      simp only [ctx.1, ctx.2.1, ctx.2.2] at run
      obtain ⟨_, w, search, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨j, hj, lo, key, firsts, owner, sz, market⟩ := search_inv hB h5 f4 valid k.toNat 5 k _ s w
        (Nat.le_refl _) rfl len (fun p => by
          rw [ite_eq_left (show k > 0 from UInt64.lt_iff_toNat_lt.mpr p)])
        (space.mono (by omega)) acc flat search
      have open_ : OpenLegReady c ms (ms[4]'(by omega)).key (Leg.read s lp) :=
        ⟨beq_iff_eq.mp fresh, beq_iff_eq.mp solvent, ⟨j, hj, lo, key⟩, owner, sz, market⟩
      have walk : PvWalk ms (Leg.read s lp).market := ⟨j, hj, lo, key, firsts⟩
      have slots : WalkSlots b (Leg.read s lp).market := ⟨j, hj, lo, key, fun l hl h1 h2 =>
        slotFacts b hl ((canonical_nonDup hB hl).mpr (firsts l hl h1 h2))⟩
      obtain ⟨w', fwd, cost⟩ := legSearch_ok b h5 f4 (space.mono (by omega)) acc valid flat open_ slots
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj (search.symm.trans (show _ = SvmStep.ok () w' from fwd))
      exact pay _ cost (fun _ _ => view ▸ ⟨open_, walk⟩) run
  obtain ⟨sum, legs⟩ := step 8 t 0 0 rfl acc (Nat.le_of_eq (congrArg UInt64.toNat top)) ctx room run
  have total : pnl.toNat = TypedChainComposition.legSum Leg.posPnl a := by
    rw [sum, TypedChainComposition.legSum, List.range_eq_range']
    simp only [UInt64.toNat_zero, Nat.zero_add]
    rfl
  exact ⟨⟨total, fun l hl act side => (legs l (Nat.zero_le _) (by omega) act side).1⟩,
    fun l hl act side => (legs l (Nat.zero_le _) (by simpa using hl) act side).2⟩

end Slots

end Percolator.Audit
