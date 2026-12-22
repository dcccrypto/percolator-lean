import LeanSVM.Verify.SymExec
import LeanSVM.Verify.HandlerAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.ConjAssumption
def Percolator.Verify.PureChainInvariants.sumBy (f : α → Nat) (xs : List α) := (xs.map f).sum

namespace Percolator.Verify.TypedPnlSolvent

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedChainComposition
open TypedAdlSafety (winnerGainKNat loserLossKNat ceilDivN)

abbrev D_PNL : Nat := POS_SCALE.toNat * K_SCALE.toNat

noncomputable def marketLegs (prog dex key : Pubkey) (db : AccountDb) (keys : List Pubkey) :
    List Leg := by
  classical
  exact keys.flatMap fun pk =>
    match db.accts pk with
    | none => []
    | some p =>
      if IsPflAcct prog p ∧ (pflOf p).dex = dex then
        ((List.range MAX_LEGS.toNat).map (legOf p)).filter (fun l => l.active != 0 && l.market == key)
      else []

def sideRaw (side : UInt8) (legs : List Leg) : Nat :=
  PureChainInvariants.sumBy (fun l => l.rawBasis.toNat) (legs.filter (·.side == side))

def legUnreal (k : Nat) (l : Leg) : Int := (l.rawBasis.toNat : Int) * ((l.entryK.toNat : Int) - k)

def sideUnreal (side : UInt8) (k : Nat) (legs : List Leg) : Int :=
  ((legs.filter (·.side == side)).map (legUnreal k)).sum

def unrealLong (m : Market) (legs : List Leg) : Int := sideUnreal SIDE_LONG m.kLong.toNat legs
def unrealShort (m : Market) (legs : List Leg) : Int := sideUnreal SIDE_SHORT m.kShort.toNat legs

structure MarketPnlSolvent (m : Market) (legs : List Leg) : Prop where
  balanced : m.oiLong = m.oiShort
  long_le_raw : m.oiLong.toNat ≤ m.rawBasisLong.toNat
  short_le_raw : m.oiShort.toNat ≤ m.rawBasisShort.toNat
  long_raw : m.rawBasisLong.toNat = sideRaw SIDE_LONG legs
  short_raw : m.rawBasisShort.toNat = sideRaw SIDE_SHORT legs
  long_adl : m.rawBasisLong.toNat * m.adlLong.toNat ≤ m.oiLong.toNat * ADL_ONE.toNat
  short_adl : m.rawBasisShort.toNat * m.adlShort.toNat ≤ m.oiShort.toNat * ADL_ONE.toNat
  solvent : (m.realizedPool.toNat : Int) * D_PNL + unrealLong m legs + unrealShort m legs ≥
    ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL

def TypedMktPnlSolventInv (prog dex : Pubkey) (db : AccountDb) (key : Pubkey) (keys : List Pubkey) : Prop :=
  keys.Nodup ∧
  (∀ pk p, db.accts pk = some p → IsPflAcct prog p → (pflOf p).dex = dex → pk ∈ keys) ∧
  ∀ a, db.accts key = some a → IsMktAcct prog a → (mktOf a).dex = dex →
    (mktOf a).status = STATUS_ACTIVE → MarketPnlSolvent (mktOf a) (marketLegs prog dex key db keys)

private theorem sideUnreal_shift (side : UInt8) (legs : List Leg) (k k' : Nat) :
    sideUnreal side k' legs = sideUnreal side k legs + (sideRaw side legs : Int) * ((k : Int) - k') := by
  unfold sideUnreal sideRaw PureChainInvariants.sumBy
  induction legs.filter (·.side == side) with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.add_mul, legUnreal, ih, Int.mul_sub]
    omega

private theorem zero_unreal {side : UInt8} {k : Nat} {ls : List Leg}
    (hk : ∀ l ∈ ls, l.side = side → l.entryK.toNat = k) : sideUnreal side k ls = 0 := by
  rw [sideUnreal, List.map_congr_left (g := fun _ => (0 : Int)) fun l hl => by
    simp [legUnreal, hk l (List.mem_filter.mp hl).1 (beq_iff_eq.mp (List.mem_filter.mp hl).2)]]
  induction ls.filter (·.side == side) <;> simp_all

private theorem settledDebt {m : Market} {ls : List Leg} (h : MarketPnlSolvent m ls)
    (hl : ∀ l ∈ ls, l.side = SIDE_LONG → l.entryK = m.kLong)
    (hs : ∀ l ∈ ls, l.side = SIDE_SHORT → l.entryK = m.kShort) :
    (m.totalPosPnl.toNat : Int) + m.insFronted.toNat ≤ m.realizedPool.toNat := by
  apply Int.le_of_mul_le_mul_right _ (show (0 : Int) < D_PNL by decide)
  simpa only [unrealLong, unrealShort, Int.add_zero,
    zero_unreal (fun l h e => congrArg UInt64.toNat (hl l h e)),
    zero_unreal (fun l h e => congrArg UInt64.toNat (hs l h e))] using h.solvent

theorem typed_bounty_not_claimable_maxFront5000 {m : Market} {legs : List Leg} {I0 SN S0 : Nat}
    (h : MarketPnlSolvent m legs) (hg : MktGlobalInv m) (hbps : m.maxFrontBps.toNat ≤ 5000)
    (hnav : I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0)
    (hcap : m.insFronted.toNat * 10000 ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat) :
    I0 * SN ≤ 2 * m.insurance.toNat * S0 ∧
    (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
      ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤ unrealLong m legs + unrealShort m legs) ∧
    ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
     (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
      m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) := by
  have hmutex := hg.2.2.2.1
  have cap := Nat.le_trans hcap (Nat.mul_le_mul_left (m.insurance.toNat + m.insFronted.toNat) hbps)
  refine ⟨Nat.le_trans hnav (Nat.mul_le_mul_right S0 (by omega)), fun hf => ?_, fun hl hr => ?_⟩
  · have hz : m.realizedPool = 0 := hmutex.resolve_right fun e => by simp [e] at hf
    exact ⟨hz, by simpa [hz] using h.solvent⟩
  · have hm := settledDebt h hl hr
    have hf : m.insFronted = 0 := by grind
    exact ⟨hf, by omega⟩

theorem settled_zero_of_empty_pool {m : Market} {legs : List Leg} (h : MarketPnlSolvent m legs)
    (hp : m.realizedPool = 0) (hl : ∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong)
    (hs : ∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) :
    m.insFronted = 0 ∧ m.totalPosPnl = 0 := by
  have hb := settledDebt h hl hs
  constructor <;> grind

theorem settled_positive_pnl_counterexample :
    ∃ m legs, MarketPnlSolvent m legs ∧ MktGlobalInv m ∧ m.maxFrontBps.toNat ≤ 5000 ∧
      m.insFronted.toNat * 10000 ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat ∧
      (∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) ∧
      (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) ∧ m.totalPosPnl ≠ 0 := by
  let m := { Market.readBytes ByteArray.empty with realizedPool := 1, totalPosPnl := 1 }
  let l := { Leg.readBytes ByteArray.empty with active := 1, posPnl := 1 }
  refine ⟨m, [l], ⟨rfl, by decide, by decide, rfl, rfl, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, Or.inr rfl, fun _ => rfl, fun _ => by decide⟩,
    by decide, by decide, ?_, ?_, by decide⟩ <;> exact fun _ h _ => List.mem_singleton.mp h ▸ rfl

private theorem oracle_rounding (oiW oi rawW rawL deltaK : Nat) (e : oi = oiW) (hw : oiW ≤ rawW)
    (hl : oi ≤ rawL) :
    rawW * winnerGainKNat oiW rawW deltaK ≤ rawL * loserLossKNat oi rawL deltaK := by
  subst e
  refine Nat.le_trans (m := oi * deltaK) ?_ ?_
  · unfold winnerGainKNat
    split
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_comm rawW _ ▸ Nat.div_mul_le_self _ _
  · unfold loserLossKNat
    split
    · exact Nat.mul_le_mul_right _ hl
    · exact Nat.mul_comm rawL _ ▸ TypedAdlSafety.le_ceilDivN_mul (by omega)

private theorem winnerStep {oi raw delta gain : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (h : Core.SimpleOps.winnerGainK oi raw delta s = .ok gain t) :
    gain.toNat = winnerGainKNat oi.toNat raw.toNat delta.toNat ∧ StepOK s t 8 := by
  refine ⟨TypedAdlSafety.winnerGainK_toNat _ _ _ _
    ((TypedAdlSafety.winnerGainK_core_refines _ _ _ _ s sp.1).mp ⟨t, h⟩), ?_⟩
  unfold Core.SimpleOps.winnerGainK at h
  split at h
  · exact ((pure_ok_iff _ _ _ _).mp h).2 ▸ StepOK.refl _ _
  · exact (mulDiv64_step sp h).2.2

private theorem loserStep {oi raw delta loss : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (h : (if raw == 0 then pure delta else mulDiv64Ceil oi delta raw) s = .ok loss t) :
    loss.toNat = loserLossKNat oi.toNat raw.toNat delta.toNat ∧ StepOK s t 8 := by
  split at h
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp_all [loserLossKNat], StepOK.refl _ _⟩
  · obtain ⟨hpos, hval, hstep⟩ := mulDiv64Ceil_step sp h
    exact ⟨by simpa [loserLossKNat, ceilDivN, Nat.ne_of_gt hpos] using hval, hstep⟩

private theorem sidePay_preserves {m : Market} {legs : List Leg} (h : MarketPnlSolvent m legs)
    (winLong : Bool) {gain loss : UInt64}
    (hg : (if winLong then m.kLong else m.kShort).toNat + gain.toNat < 2 ^ 64)
    (hl : loss.toNat ≤ (if winLong then m.kShort else m.kLong).toNat)
    (hf : (if winLong then m.rawBasisLong else m.rawBasisShort).toNat * gain.toNat ≤
          (if winLong then m.rawBasisShort else m.rawBasisLong).toNat * loss.toNat) :
    MarketPnlSolvent (if winLong then { m with kLong := m.kLong + gain, kShort := m.kShort - loss }
      else { m with kShort := m.kShort + gain, kLong := m.kLong - loss }) legs := by
  have hs := h.solvent
  unfold unrealLong unrealShort at hs
  have hf' := Int.ofNat_le.mpr hf
  cases winLong <;> simp only [Bool.false_eq_true, ↓reduceIte] at hg hl hf' <;>
    refine ⟨h.balanced, h.long_le_raw, h.short_le_raw, h.long_raw, h.short_raw, h.long_adl, h.short_adl, ?_⟩ <;>
    simp only [unrealLong, unrealShort, Bool.false_eq_true, ↓reduceIte] <;>
    rw [sideUnreal_shift SIDE_LONG legs m.kLong.toNat,
        sideUnreal_shift SIDE_SHORT legs m.kShort.toNat, ← h.long_raw, ← h.short_raw,
        u64_add_toNat hg, u64_sub_toNat hl, Int.natCast_add, Int.ofNat_sub hl] <;>
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg] <;>
    omega

theorem op4_oracle_update_preserves_pnlSolvent {p : Ptr} {s t : SvmState}
    {winLong : Bool} {delta : UInt64} {legs : List Leg}
    (hp : SpanValid p Market.size) (sp : StackRoom s 16)
    (run : Core.SimpleOps.applySidePay p winLong delta s = .ok () t)
    (h : MarketPnlSolvent (Market.read s p) legs) :
    MarketPnlSolvent (Market.read t p) legs := by
  unfold Core.SimpleOps.applySidePay Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong
    Market.get_rawBasisShort at run
  split at run
  · exact ((pure_ok_iff _ _ _ _).mp run).2 ▸ h
  cases winLong
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    svm_peel_fast run
    obtain ⟨gain, sG, hGain, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
    obtain ⟨hg, stG, fG, -⟩ := winnerStep (sp.mono (by decide)) hGain
    obtain ⟨_, sA, hAdd, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
    obtain ⟨loss, sL, hLoss, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
    obtain ⟨hl, -, fL, -⟩ := loserStep ((((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp hAdd).2.2.2) ▸ stG.room_after sp) hLoss
    obtain ⟨_, _, hSub, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp run
    have rG : Market.read sG p = Market.read s p := by svm_frame_close
    have rL : Market.read sL p = Market.read sA p := by svm_frame_close
  · obtain ⟨ha, _, _, hbound, _⟩ := Market.read_after_add_kShort _ _ _ _ _ hp hAdd
    obtain ⟨hb, _, _, hle, _⟩ := Market.read_after_sub_kLong _ _ _ _ _ _ hp hSub
    rw [rL, ha, rG] at hb hle
    exact hb ▸ sidePay_preserves h false (rG ▸ hbound) hle (hg ▸ hl ▸
      oracle_rounding _ _ _ _ _ (congrArg UInt64.toNat h.balanced) h.short_le_raw h.long_le_raw)
  · obtain ⟨ha, _, _, hbound, _⟩ := Market.read_after_add_kLong _ _ _ _ _ hp hAdd
    obtain ⟨hb, _, _, hle, _⟩ := Market.read_after_sub_kShort _ _ _ _ _ _ hp hSub
    rw [rL, ha, rG] at hb hle
    exact hb ▸ sidePay_preserves h true (rG ▸ hbound) hle (hg ▸ hl ▸
      oracle_rounding _ _ _ _ _ (congrArg UInt64.toNat h.balanced.symm) h.long_le_raw h.short_le_raw)

theorem oracle_price_and_funding_preserve_pnlSolvent {p : Ptr} {s a b c t : SvmState}
    {priceLong fundingLong : Bool} {priceDelta fundingDelta price slot : UInt64} {legs : List Leg}
    (hp : SpanValid p Market.size) (sp : StackRoom s 16) (sa : StackRoom a 16)
    (pricePay : Core.SimpleOps.applySidePay p priceLong priceDelta s = .ok () a)
    (fundingPay : Core.SimpleOps.applySidePay p fundingLong fundingDelta a = .ok () b)
    (setPrice : Market.set_markPrice p price b = .ok () c)
    (setSlot : Market.set_lastOracleSlot p slot c = .ok () t)
    (h : MarketPnlSolvent (Market.read s p) legs) : MarketPnlSolvent (Market.read t p) legs := by
  have hf := op4_oracle_update_preserves_pnlSolvent hp sa fundingPay
    (op4_oracle_update_preserves_pnlSolvent hp sp pricePay h)
  rw [(Market.read_after_set_lastOracleSlot _ _ _ _ hp setSlot).1,
    (Market.read_after_set_markPrice _ _ _ _ hp setPrice).1]
  exact ⟨hf.balanced, hf.long_le_raw, hf.short_le_raw, hf.long_raw, hf.short_raw,
    hf.long_adl, hf.short_adl, hf.solvent⟩

def poolNet (m : Market) : Int := (m.realizedPool.toNat : Int) - m.totalPosPnl.toNat - m.insFronted.toNat

@[local simp] private theorem unreal_append (side : UInt8) (k : Nat) (xs ys : List Leg) :
    sideUnreal side k (xs ++ ys) = sideUnreal side k xs + sideUnreal side k ys := by
  simp [sideUnreal, List.sum_append]

@[local simp] private theorem sideRaw_append (side : UInt8) (xs ys : List Leg) :
    sideRaw side (xs ++ ys) = sideRaw side xs + sideRaw side ys := by
  simp [sideRaw, PureChainInvariants.sumBy, List.sum_append]

private theorem replace_solvent {m m' : Market} {xs ys old new : List Leg}
    (h : MarketPnlSolvent m (xs ++ old ++ ys)) (hkL : m'.kLong = m.kLong) (hkS : m'.kShort = m.kShort)
    (delta : (poolNet m' - poolNet m) * D_PNL + (unrealLong m' new + unrealShort m' new) ≥
      unrealLong m old + unrealShort m old) :
    (m'.realizedPool.toNat : Int) * D_PNL +
      unrealLong m' (xs ++ new ++ ys) + unrealShort m' (xs ++ new ++ ys) ≥
      ((m'.totalPosPnl.toNat : Int) + m'.insFronted.toNat) * D_PNL := by
  have hpre := h.solvent
  simp only [poolNet, unrealLong, unrealShort, hkL, hkS, unreal_append, Int.sub_mul, Int.add_mul] at hpre delta ⊢
  omega

private theorem settled_unreal {m : Market} {ls : List Leg}
    (hs : ∀ l ∈ ls, l.entryK.toNat = TypedChainComposition.kSideOf m l.side) :
    unrealLong m ls = 0 ∧ unrealShort m ls = 0 := by
  refine ⟨zero_unreal ?_, zero_unreal ?_⟩ <;>
    (intro l hm he
     simpa [TypedChainComposition.kSideOf, he, show (SIDE_SHORT == SIDE_LONG) = false from rfl] using hs l hm)

theorem settle_noSatLoss {w : TypedWorld} {db : AccountDb} {mk pk : Pubkey} {m p : ChainAcct} {j : Nat}
    (noSat : TypedNoSatLoss w db)
    (hm : db.accts mk = some m) (ml : IsMktAcct w.progId m) (md : (mktOf m).dex = w.dexKey)
    (ma : (mktOf m).status = STATUS_ACTIVE)
    (hp : db.accts pk = some p) (pl : IsPflAcct w.progId p) (pd : (pflOf p).dex = w.dexKey)
    (hj : j < MAX_LEGS.toNat) (ha : (legOf p j).active ≠ 0) (hk : (legOf p j).market = mk)
    (hs : (legOf p j).side ≠ SIDE_FLAT) (hr : 0 < (legOf p j).rawBasis.toNat)
    (hl : TypedChainComposition.kSideOf (mktOf m) (legOf p j).side < (legOf p j).entryK.toNat) :
    (legOf p j).rawBasis.toNat * ((legOf p j).entryK.toNat - TypedChainComposition.kSideOf (mktOf m) (legOf p j).side) ≤
      (UInt64.size - 1) * D_PNL :=
  noSat mk m hm ml md ma pk p j hp pl pd hj ha hk hs hr hl

theorem settle_loss_covers_exact {raw diff loss : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (noSat : raw.toNat * diff.toNat ≤ (UInt64.size - 1) * D_PNL)
    (run : mulDiv64CeilSat raw diff (POS_SCALE * K_SCALE) s = .ok loss t) :
    raw.toNat * diff.toNat ≤ loss.toNat * D_PNL := by
  have hc := TypedAdlSafety.ceilDivN_le_of_le_mul (show 0 < D_PNL by decide) noSat
  have hv : loss.toNat = ceilDivN (raw.toNat * diff.toNat) D_PNL :=
    (mulDiv64CeilSat_spec (by decide) sp run).1.trans (Nat.min_eq_right hc)
  exact hv ▸ TypedAdlSafety.le_ceilDivN_mul (by decide)

theorem settle_gain_le_exact {raw diff gain : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (run : mulDiv64Sat raw diff (POS_SCALE * K_SCALE) s = .ok gain t) :
    gain.toNat * D_PNL ≤ raw.toNat * diff.toNat := by
  exact (mulDiv64Sat_spec (by decide) sp run).1 ▸
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)

structure PositionFieldsUnchanged (m m' : Market) : Prop where
  oiLong : m'.oiLong = m.oiLong
  oiShort : m'.oiShort = m.oiShort
  rawLong : m'.rawBasisLong = m.rawBasisLong
  rawShort : m'.rawBasisShort = m.rawBasisShort
  adlLong : m'.adlLong = m.adlLong
  adlShort : m'.adlShort = m.adlShort
  kLong : m'.kLong = m.kLong
  kShort : m'.kShort = m.kShort

theorem kernel_settle_preserves_pnlSolvent {m m' : Market} {xs ys : List Leg} {l l' : Leg}
    (h : MarketPnlSolvent m (xs ++ [l] ++ ys)) (fields : PositionFieldsUnchanged m m')
    (side : l'.side = l.side) (raw : l'.rawBasis = l.rawBasis)
    (entry : l'.entryK.toNat = TypedChainComposition.kSideOf m' l'.side) {credited paid : Nat}
    (posting : poolNet m' - poolNet m = (paid : Int) - credited)
    (coverage : ((paid : Int) - credited) * D_PNL ≥ unrealLong m [l] + unrealShort m [l]) :
    MarketPnlSolvent m' (xs ++ [l'] ++ ys) := by
  have settled := settled_unreal (m := m') (ls := [l']) (by simpa using entry)
  have sameRaw (s : UInt8) : sideRaw s [l'] = sideRaw s [l] := by
    simp only [sideRaw, PureChainInvariants.sumBy, List.filter_cons, List.filter_nil, side]
    split <;> simp [raw]
  obtain ⟨balanced, longLe, shortLe, longRaw, shortRaw, longAdl, shortAdl, -⟩ := id h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    replace_solvent h fields.kLong fields.kShort (by simpa [posting, settled.1, settled.2] using coverage)⟩
  all_goals simp only [fields.oiLong, fields.oiShort, fields.rawLong, fields.rawShort, fields.adlLong,
    fields.adlShort, sideRaw_append, sameRaw] at *
  all_goals assumption

theorem deriveAdl_respects_raw {oi raw adl : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (hoi : oi.toNat ≤ raw.toNat) (run : deriveAdlU64 oi raw s = .ok adl t) :
    raw.toNat * adl.toNat ≤ oi.toNat * ADL_ONE.toNat := by
  rw [(deriveAdlU64_spec sp run).1]
  split
  · rename_i h
    rcases h with rfl | he
    · simp
    · simp [Nat.le_antisymm hoi (UInt64.le_iff_toNat_le.mp he), c_adl_one]
  · rw [Nat.mul_comm raw.toNat, Nat.mul_comm oi.toNat, c_adl_one]
    exact Nat.div_mul_le_self _ _

theorem trade_open_raw_covers_qty {qty oi raw add : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (run : postAdlRawAddU64 qty oi raw s = .ok add t) : qty.toNat ≤ add.toNat := by
  rw [(postAdlRawAddU64_spec sp run).1]
  (repeat' split) <;> omega

theorem kernel_trade_preserves_pnlSolvent {m m' : Market} {xs ys old new : List Leg}
    (h : MarketPnlSolvent m (xs ++ old ++ ys)) (hkL : m'.kLong = m.kLong) (hkS : m'.kShort = m.kShort)
    (sameNet : poolNet m' = poolNet m)
    (oldSettled : ∀ l ∈ old, l.entryK.toNat = TypedChainComposition.kSideOf m l.side)
    (newSettled : ∀ l ∈ new, l.entryK.toNat = TypedChainComposition.kSideOf m' l.side)
    (balance : m'.oiLong = m'.oiShort)
    (rawL : m'.rawBasisLong.toNat = sideRaw SIDE_LONG (xs ++ new ++ ys))
    (rawS : m'.rawBasisShort.toNat = sideRaw SIDE_SHORT (xs ++ new ++ ys))
    (oiL : m'.oiLong.toNat ≤ m'.rawBasisLong.toNat) (oiS : m'.oiShort.toNat ≤ m'.rawBasisShort.toNat)
    (adlL : m'.rawBasisLong.toNat * m'.adlLong.toNat ≤ m'.oiLong.toNat * ADL_ONE.toNat)
    (adlS : m'.rawBasisShort.toNat * m'.adlShort.toNat ≤ m'.oiShort.toNat * ADL_ONE.toNat) :
    MarketPnlSolvent m' (xs ++ new ++ ys) := by
  exact ⟨balance, oiL, oiS, rawL, rawS, adlL, adlS,
    replace_solvent h hkL hkS (by simp [sameNet, settled_unreal oldSettled, settled_unreal newSettled])⟩

theorem liquidation_dust_snap (remaining rawL rawS adlL adlS : UInt64) :
    let belowFloor := (rawL > 0 && adlL < ADL_MIN) || (rawS > 0 && adlS < ADL_MIN)
    let oi := if remaining > 0 && belowFloor then 0 else remaining
    oi = 0 ∨ (rawL > 0 → ADL_MIN ≤ adlL) ∧ (rawS > 0 → ADL_MIN ≤ adlS) := by
  dsimp only
  by_cases hpos : remaining > 0
  · split <;> simp_all
  · exact Or.inl (by simp [u64_eq_zero_of_not_pos hpos])

theorem kernel_liq_and_clear_preserves_pnlSolvent {m m' : Market} {xs ys : List Leg} {l : Leg}
    (h : MarketPnlSolvent m (xs ++ [l] ++ ys)) (hkL : m'.kLong = m.kLong) (hkS : m'.kShort = m.kShort)
    (sameNet : poolNet m' = poolNet m) (settled : l.entryK.toNat = TypedChainComposition.kSideOf m l.side)
    (balance : m'.oiLong = m'.oiShort)
    (rawL : m'.rawBasisLong.toNat = sideRaw SIDE_LONG (xs ++ ys))
    (rawS : m'.rawBasisShort.toNat = sideRaw SIDE_SHORT (xs ++ ys))
    (oiL : m'.oiLong.toNat ≤ m'.rawBasisLong.toNat) (oiS : m'.oiShort.toNat ≤ m'.rawBasisShort.toNat)
    {sL tL sS tS : SvmState} (spL : StackRoom sL 8) (spS : StackRoom sS 8)
    (adlL : deriveAdlU64 m'.oiLong m'.rawBasisLong sL = .ok m'.adlLong tL)
    (adlS : deriveAdlU64 m'.oiShort m'.rawBasisShort sS = .ok m'.adlShort tS) :
    MarketPnlSolvent m' (xs ++ ys) := by
  simpa using kernel_trade_preserves_pnlSolvent (new := []) h hkL hkS sameNet
    (by simpa using settled) (by simp) balance (by simpa using rawL) (by simpa using rawS)
    oiL oiS (deriveAdl_respects_raw spL oiL adlL) (deriveAdl_respects_raw spS oiS adlS)

private def witnessDex : Ptr := ACC_MEM_LO
private def witnessMarket : Ptr := witnessDex + 1024
private def witnessShort : Ptr := witnessMarket + 1024
private def witnessLong : Ptr := witnessShort + 1024

private def witnessState (status : UInt8) : SvmState :=
  let s : SvmState := List.foldl (fun st (p, v) => st.writeU32 p v.toUInt32) { mem := fun _ => 0 }
    [ (witnessMarket + Market.oiLongOff, POS_SCALE), (witnessMarket + Market.oiShortOff, POS_SCALE),
      (witnessMarket + Market.rawBasisLongOff, POS_SCALE), (witnessMarket + Market.rawBasisShortOff, POS_SCALE),
      (witnessMarket + Market.adlLongOff, ADL_ONE), (witnessMarket + Market.adlShortOff, ADL_ONE),
      (witnessMarket + Market.totalPosPnlOff, 1),
      (legPtrAt witnessShort 0 + Leg.rawBasisOff, POS_SCALE), (legPtrAt witnessShort 0 + Leg.entryKOff, K_SCALE),
      (legPtrAt witnessLong 0 + Leg.rawBasisOff, POS_SCALE), (legPtrAt witnessLong 0 + Leg.posPnlOff, 1) ]
  (((s.writeU8 (witnessMarket + Market.statusOff) status).writeU8 (legPtrAt witnessShort 0 + Leg.activeOff) 1).writeU8
    (legPtrAt witnessShort 0 + Leg.sideOff) SIDE_SHORT).writeU8
    (legPtrAt witnessLong 0 + Leg.activeOff) 1 |>.writeU8 (legPtrAt witnessLong 0 + Leg.sideOff) SIDE_LONG

private def witnessLegs (s : SvmState) : List Leg :=
  [Leg.read s (legPtrAt witnessLong 0), Leg.read s (legPtrAt witnessShort 0)]

private def witnessPre : SvmState := witnessState STATUS_ACTIVE
private def witnessSettle := settleAndRefreshLeg witnessDex witnessMarket witnessShort 0 1 true witnessPre
private def witnessClose :=
  closeSingleLegSide witnessMarket Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
    POS_SCALE true (witnessState STATUS_WINDDOWN)

theorem uncovered_settlement_counterexample :
    ∃ d m p s t long : UInt64, ∃ pre post : SvmState,
      MarketPnlSolvent (Market.read pre m) [Leg.read pre (legPtrAt long 0), Leg.read pre (legPtrAt p 0)] ∧
      settleAndRefreshLeg d m p s t true pre = .ok 1 post ∧
      (Market.read post m).status = STATUS_WINDDOWN ∧
      (Leg.read pre (legPtrAt p 0)).rawBasis.toNat *
          ((Leg.read pre (legPtrAt p 0)).entryK.toNat - (Market.read pre m).kShort.toNat) ≤
        (UInt64.size - 1) * D_PNL ∧
      ¬ MarketPnlSolvent (Market.read post m)
        [Leg.read post (legPtrAt long 0), Leg.read post (legPtrAt p 0)] := by
  have obs : match witnessSettle with
      | .ok sf t => sf = 1 ∧ (Market.read t witnessMarket).status = STATUS_WINDDOWN ∧
          ¬ ((Market.read t witnessMarket).realizedPool.toNat : Int) * D_PNL +
            unrealLong (Market.read t witnessMarket) (witnessLegs t) +
            unrealShort (Market.read t witnessMarket) (witnessLegs t) ≥
            (((Market.read t witnessMarket).totalPosPnl.toNat : Int) +
              (Market.read t witnessMarket).insFronted.toNat) * D_PNL
      | .err _ _ => False := by
    change 1 = (1 : UInt64) ∧ STATUS_WINDDOWN = STATUS_WINDDOWN ∧
      ¬ ((0 : Int) * D_PNL + 0 + 0 ≥ (1 + 0) * D_PNL)
    decide
  cases hrun : witnessSettle with
  | err _ _ => simp only [hrun] at obs
  | ok sf t =>
    rw [hrun] at obs
    obtain ⟨rfl, st, viol⟩ := obs
    exact ⟨witnessDex, witnessMarket, witnessShort, 0, 1, witnessLong, witnessPre, t,
      ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      hrun, st, by decide, fun h => viol h.solvent⟩

theorem winddown_close_counterexample :
    ∃ m : Ptr, ∃ s t : SvmState, ∃ ls : List Leg,
      MarketPnlSolvent (Market.read s m) ls ∧ (Market.read s m).status = STATUS_WINDDOWN ∧
      closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff POS_SCALE true s = .ok () t ∧
      (Market.read t m).oiLong ≠ (Market.read t m).oiShort := by
  have obs : match witnessClose with
      | .ok _ t => (Market.read t witnessMarket).oiLong ≠ (Market.read t witnessMarket).oiShort
      | .err _ _ => False := by
    change (0 : UInt64) ≠ POS_SCALE
    decide
  cases hrun : witnessClose with
  | err _ _ => simp only [hrun] at obs
  | ok u t =>
    rw [hrun] at obs
    let pre := witnessState STATUS_WINDDOWN
    exact ⟨witnessMarket, pre, t, witnessLegs pre,
      ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, hrun, obs⟩

theorem loser_payment_poolNet {d m p lp : Ptr} {s t : SvmState} {pay : UInt64}
    (f : Frame d m p lp) (run : creditMarketFromLoser d m pay s = .ok () t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) + pay.toNat := by
  obtain ⟨_, mt, ctx, _, he, _, _⟩ := creditMarketFromLoser_spec f pay s t rfl rfl rfl rfl run
  have bound := (creditMarketFromLoser_bounds f pay s t rfl rfl rfl rfl run).1
  have hfront : (minU pay (Market.read s m).insFronted).toNat ≤ (Market.read s m).insFronted.toNat := by omega
  have hrem := u64_sub_toNat (show (minU pay (Market.read s m).insFronted).toNat ≤ pay.toNat by omega)
  rw [ctx.rm, he]
  simp only [poolNet, u64_sub_toNat hfront, u64_add_toNat (hrem ▸ bound), hrem]
  omega

theorem winner_realization_poolNet {d m p lp : Ptr} {s t : SvmState} {pos ret : UInt64}
    (f : Frame d m p lp) (sp : StackRoom s 8) (room : (Market.read s m).insFronted.toNat + pos.toNat < 2 ^ 64)
    (run : realizeWinnerPnl d m p pos s = .ok ret t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) := by
  rcases realizeWinnerPnl_spec f pos ret s t rfl rfl rfl rfl sp run with
    ⟨_, ctx⟩ | ⟨_, hpos, _, mt, _, ctx, _, _, _, _, paid⟩
  · rw [ctx.rm]
  rw [ctx.rm]
  rcases paid with ⟨hpool, _, he, _⟩ | ⟨_, he, _⟩
  · simp only [he, poolNet, u64_sub_toNat (Nat.le_trans hpos hpool), u64_sub_toNat hpos]
    omega
  · let fp := minU pos (Market.read s m).realizedPool
    have hm : fp.toNat = min pos.toNat (Market.read s m).realizedPool.toNat := minU_toNat _ _
    have hR : fp.toNat ≤ (Market.read s m).realizedPool.toNat := by omega
    have hrest := u64_sub_toNat (show fp.toNat ≤ pos.toNat by omega)
    have hF : (Market.read s m).insFronted.toNat + (pos - fp).toNat < 2 ^ 64 := by omega
    dsimp only [fp] at hm hR hF hrest
    simp only [he, poolNet, u64_sub_toNat hR, u64_sub_toNat hpos, u64_add_toNat hF, hrest]
    omega

theorem settleAndRefreshLeg_preserves_of_covered_posting {d m p : Ptr} {idx slot rr : UInt64}
    {s t : SvmState} {ab : Bool} {xs ys : List Leg} {paid credited : Nat}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (sp : StackRoom s (40 + 8 + 8))
    (sf : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (rwinner : ∀ pp sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (run : settleAndRefreshLeg d m p idx slot ab s = .ok rr t)
    (h : MarketPnlSolvent (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys))
    (fields : PositionFieldsUnchanged (Market.read s m) (Market.read t m))
    (side : (Leg.read t (legPtrAt p idx)).side = (Leg.read s (legPtrAt p idx)).side)
    (raw : (Leg.read t (legPtrAt p idx)).rawBasis = (Leg.read s (legPtrAt p idx)).rawBasis)
    (entry : (Leg.read t (legPtrAt p idx)).entryK.toNat =
      TypedChainComposition.kSideOf (Market.read t m) (Leg.read t (legPtrAt p idx)).side)
    (posting : poolNet (Market.read t m) - poolNet (Market.read s m) = (paid : Int) - credited)
    (coverage : ((paid : Int) - credited) * D_PNL ≥
      unrealLong (Market.read s m) [Leg.read s (legPtrAt p idx)] +
      unrealShort (Market.read s m) [Leg.read s (legPtrAt p idx)]) :
    MarketPnlSolvent (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) ∧
    bucketSum (Dex.read t d) = bucketSum (Dex.read s d) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, buckets, _⟩, _, other⟩ :=
    settleAndRefreshLeg_spec pf hi slot ab s t rr rfl rfl rfl rfl sp sf rwinner run
  exact ⟨kernel_settle_preserves_pnlSolvent h fields side raw entry posting coverage, ctx.rd ▸ buckets, other⟩

theorem active_closeLong_readback {p rawClose : UInt64} {s t : SvmState} (hp : SpanValid p Market.size)
    (sp : StackRoom s 16)
    (run : closeSingleLegSide p Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose false s = .ok () t) :
    let m := Market.read s p
    (m.oiLong = 0 ∨ (if m.rawBasisLong = 0 then 0 else if m.oiLong ≥ m.rawBasisLong then rawClose.toNat
      else rawClose.toNat * m.oiLong.toNat / m.rawBasisLong.toNat) = 0) ∧
    rawClose.toNat ≤ m.rawBasisLong.toNat ∧
    ∃ adl, Market.read t p = { m with rawBasisLong := m.rawBasisLong - rawClose, adlLong := adl } ∧
      (m.oiLong.toNat ≤ m.rawBasisLong.toNat →
        (m.rawBasisLong - rawClose).toNat * adl.toNat ≤ m.oiLong.toNat * ADL_ONE.toNat) := by
  unfold closeSingleLegSide at run
  svm_peel_fast run
  obtain ⟨cap, sCap, hCap, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨hCapVal, hCapOk⟩ := legCloseCap_spec (sp.mono (by decide)) hCap
  have hMcap : Market.read sCap p = Market.read s p :=
    Market.read_eq_of_memStackOr hp hCapOk.2.1 (fun _ _ h => h)
  obtain ⟨_, s2, req, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨hz, hs2⟩ := (require_ok_iff _ _ _ _ _).mp req
  rw [hs2] at run
  have hCond : (Market.read s p).oiLong = 0 ∨
      (if (Market.read s p).rawBasisLong = 0 then 0
        else if (Market.read s p).oiLong ≥ (Market.read s p).rawBasisLong then rawClose.toNat
        else rawClose.toNat * (Market.read s p).oiLong.toNat / (Market.read s p).rawBasisLong.toNat) = 0 := by
    rcases (Bool.or_eq_true _ _).mp hz with h0 | hC
    · exact Or.inl (beq_iff_eq.mp h0)
    · rw [beq_iff_eq.mp hC, UInt64.toNat_zero] at hCapVal
      exact Or.inr hCapVal.symm
  obtain ⟨r', s1sub, sub, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨hle, rfl, _, hs1⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp sub
  rw [hs1] at run
  obtain ⟨_, middle, setRaw, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨adl, s1, derive, hAdl⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨hraw, _⟩ := Market.read_after_set_rawBasisLong _ _ _ _ hp setRaw
  have hsp : StackRoom middle 8 := StackRoom.of_sp_eq (hCapOk.1.room_after (need := 8) sp) (storeU64_sp setRaw)
  have frame := (deriveAdlU64_spec hsp derive).2.2.2.1
  obtain ⟨hAdl', _⟩ := Market.read_after_set_adlLong _ _ _ _ hp hAdl
  refine ⟨hCond, hle, adl, ?_, fun hOiLe => ?_⟩
  · rw [hAdl', show Market.read s1 p = Market.read middle p by svm_frame_close, hraw, hMcap]
    rfl
  · have hle' : rawClose.toNat ≤ (Market.read s p).rawBasisLong.toNat := hle
    have hOiLe' : (Market.read s p).oiLong.toNat ≤ ((Market.read s p).rawBasisLong - rawClose).toNat := by
      rcases hCond with h0 | hC
      · rw [h0, UInt64.toNat_zero]
        exact Nat.zero_le _
      · rw [MathAuto.toNat_sub_eq hle']
        by_cases hzOi : (Market.read s p).oiLong.toNat = 0
        · rw [hzOi]
          exact Nat.zero_le _
        · have hOiPos : 0 < (Market.read s p).oiLong.toNat := Nat.pos_of_ne_zero hzOi
          have hRawPos : 0 < (Market.read s p).rawBasisLong.toNat := Nat.lt_of_lt_of_le hOiPos hOiLe
          have hRawNe : (Market.read s p).rawBasisLong ≠ 0 := fun e => by simp [e] at hRawPos
          simp only [hRawNe, ↓reduceIte] at hC
          by_cases hGe : (Market.read s p).oiLong ≥ (Market.read s p).rawBasisLong
          · simp only [hGe, ↓reduceIte] at hC
            rw [hC]
            exact hOiLe
          · simp only [hGe, ↓reduceIte] at hC
            have hMulLt : rawClose.toNat * (Market.read s p).oiLong.toNat <
                (Market.read s p).rawBasisLong.toNat := by
              by_cases hLt : rawClose.toNat * (Market.read s p).oiLong.toNat < (Market.read s p).rawBasisLong.toNat
              · exact hLt
              · have := Nat.div_pos (Nat.le_of_not_lt hLt) hRawPos
                omega
            by_cases hRc : rawClose.toNat = 0
            · rw [hRc]
              exact hOiLe
            · have hRcPos : 0 < rawClose.toNat := Nat.pos_of_ne_zero hRc
              obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hRcPos)
              obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hOiPos)
              have hProd : rawClose.toNat + (Market.read s p).oiLong.toNat ≤
                  rawClose.toNat * (Market.read s p).oiLong.toNat + 1 := by
                rw [ha', hb']
                simp only [Nat.succ_mul, Nat.mul_succ]
                omega
              omega
    exact deriveAdl_respects_raw hsp hOiLe' derive

private theorem closeCap_frame {rawB oi raw r : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCap rawB oi raw s = .ok r t) : SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨lo, hi⟩
  svm_symexec +split h using [legCloseCap]
  all_goals apply AccountFrameAuto.StepFrame.iff_symFrame.mp
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose

/-- The two `deriveAdlU64` calls that follow the guards of `bilateralReduceCore`. -/
private theorem checked_adl_tail {oiL oiS rL rS : UInt64} {k : UInt64 → UInt64 → SolanaM Unit}
    {u t : SvmState} (room : StackRoom u 16) (hL : oiL ≤ rL) (hS : oiS ≤ rS)
    (run : (deriveAdlU64 oiL rL >>= fun a => deriveAdlU64 oiS rS >>= fun b => k a b) u = .ok () t) :
    ∃ (a b : UInt64) (sa sb : SvmState), oiL.toNat ≤ rL.toNat ∧ oiS.toNat ≤ rS.toNat ∧
      deriveAdlU64 oiL rL u = .ok a sa ∧ deriveAdlU64 oiS rS sa = .ok b sb ∧
      rL.toNat * a.toNat ≤ oiL.toNat * ADL_ONE.toNat ∧ rS.toNat * b.toNat ≤ oiS.toNat * ADL_ONE.toNat := by
  obtain ⟨a, sa, deriveL, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨b, sb, deriveS, _⟩ := (bind_ok_iff _ _ _ _ _).mp run
  have spL := room.mono (by decide : 8 ≤ 16)
  have spS := (deriveAdlU64_spec spL deriveL).2.2.1.room_after room
  exact ⟨a, b, sa, sb, UInt64.le_iff_toNat_le.mp hL, UInt64.le_iff_toNat_le.mp hS, deriveL, deriveS,
    deriveAdl_respects_raw spL (UInt64.le_iff_toNat_le.mp hL) deriveL,
    deriveAdl_respects_raw spS (UInt64.le_iff_toNat_le.mp hS) deriveS⟩

/-- Checked sides of `bilateralReduceCore` over the effective reductions `redL'`/`redS'` it debits
    (#236/#237: the requested `redL`/`redS`, or the whole leg `rawBasis` of a 0-cap remainder). -/
theorem bilateralReduceCore_checked_sides {m p q : Ptr} {i j qty redL redS slot : UInt64}
    {s t : SvmState} {requirePosRemEff : Bool} (sp : StackRoom s 32)
    (run : bilateralReduceCore m p q i j qty redL redS slot requirePosRemEff s = .ok () t) :
    let pre := Market.read s m
    let oiL := pre.oiLong - qty
    let oiS := pre.oiShort - qty
    ∃ (redL' redS' a b : UInt64) (s₀ sa sb : SvmState),
      (redL' = redL ∨ redL' = (Leg.read s (legPtrAt p i)).rawBasis) ∧
      (redS' = redS ∨ redS' = (Leg.read s (legPtrAt q j)).rawBasis) ∧
      (pre.oiLong = pre.oiShort → oiL = oiS) ∧
      oiL.toNat ≤ (pre.rawBasisLong - redL).toNat ∧ oiS.toNat ≤ (pre.rawBasisShort - redS).toNat ∧
      oiL.toNat ≤ (pre.rawBasisLong - redL').toNat ∧ oiS.toNat ≤ (pre.rawBasisShort - redS').toNat ∧
      deriveAdlU64 oiL (pre.rawBasisLong - redL') s₀ = .ok a sa ∧
      deriveAdlU64 oiS (pre.rawBasisShort - redS') sa = .ok b sb ∧
      (pre.rawBasisLong - redL').toNat * a.toNat ≤ oiL.toNat * ADL_ONE.toNat ∧
      (pre.rawBasisShort - redS').toNat * b.toNat ≤ oiS.toNat * ADL_ONE.toNat := by
  unfold bilateralReduceCore at run
  svm_symexec +split run using [closeCap_frame]
  all_goals
    obtain ⟨a, b, sa, sb, hL, hS, dL, dS, bL, bS⟩ := checked_adl_tail
      (by first
        | exact MathSpecs.StackStep.room_after (need := 16) (sp.mono (by decide)) hstack
        | exact sp.mono (by decide)) (by conj_assumption) (by conj_assumption) run
    exact ⟨_, _, a, b, _, sa, sb, by first | exact Or.inl rfl | exact Or.inr rfl,
      by first | exact Or.inl rfl | exact Or.inr rfl, fun he => congrArg (· - qty) he,
      UInt64.le_iff_toNat_le.mp (by conj_assumption), UInt64.le_iff_toNat_le.mp (by conj_assumption),
      hL, hS, dL, dS, bL, bS⟩

theorem typed_chain_bounty_not_claimable_maxFront5000
    {prog dex key : Pubkey} {db : AccountDb} {keys : List Pubkey} {a : ChainAcct}
    {I0 SN S0 : Nat} (h : TypedMktPnlSolventInv prog dex db key keys)
    (ha : db.accts key = some a) (live : IsMktAcct prog a) (sameDex : (mktOf a).dex = dex)
    (active : (mktOf a).status = STATUS_ACTIVE) :
    let m := mktOf a
    let legs := marketLegs prog dex key db keys
    MktGlobalInv m → m.maxFrontBps.toNat ≤ 5000 →
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 →
    m.insFronted.toNat * 10000 ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat →
    I0 * SN ≤ 2 * m.insurance.toNat * S0 ∧
      (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
        ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤ unrealLong m legs + unrealShort m legs) ∧
      ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
       (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
        m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) :=
  typed_bounty_not_claimable_maxFront5000 (h.2.2 a ha live sameDex active)

theorem oracle_rounding_gap (oi raw deltaK : Nat) (hraw : 0 < raw) (hoi : oi ≤ raw) :
    winnerGainKNat oi raw deltaK ≤ loserLossKNat oi raw deltaK ∧
      loserLossKNat oi raw deltaK ≤ winnerGainKNat oi raw deltaK + 1 :=
  TypedAdlSafety.gain_le_loss_le_gain_add_one oi raw deltaK hraw hoi

/-- Record-level effect of `ResolveMarket` on a cleared wind-down market: the exact
    update proved by `TypedSimpleSpecs.resolveMarket_effect`. -/
def resolvedMarketOf (m : Market) : Market :=
  { m with status := STATUS_RESOLVED, resolvedNum := min m.realizedPool m.totalPosPnl,
           resolvedDen := m.totalPosPnl, insFronted := 0 }

/-- Pro-rata payout of a resolved claim of `c` units: `⌊c * resolvedNum / resolvedDen⌋`,
    matching `TypedTradeAndLiqSpecs.resolvedPayout` and the pure `claimPay`. -/
def resolvedPayoutOf (m : Market) (c : Nat) : Nat :=
  c * m.resolvedNum.toNat / m.resolvedDen.toNat

/-- General wind-down to resolved pro-rata exit: even when the settle-to-winddown
    transition left an uncovered shortfall (`realizedPool * D_PNL < totalPosPnl`), once
    OI is cleared and `ResolveMarket` locks `(resolvedNum, resolvedDen)` as above, every
    `ClaimResolved` payout is the floored pro-rata share and the total of all payouts is
    at most `realizedPool` (the pro-rata sum bound): zero further shortfall. -/
theorem winddown_shortfall_proRata_exit_solvent {m : Market} {claims : List Nat}
    (hstatus : m.status = STATUS_WINDDOWN) (hoiL : m.oiLong = 0) (hoiS : m.oiShort = 0)
    (hshort : m.realizedPool.toNat * D_PNL < m.totalPosPnl.toNat)
    (hpos : 0 < m.totalPosPnl.toNat) (hsum : claims.sum ≤ m.totalPosPnl.toNat) :
    m.status = STATUS_WINDDOWN ∧ m.oiLong = 0 ∧ m.oiShort = 0 ∧
    (resolvedMarketOf m).status = STATUS_RESOLVED ∧
    (resolvedMarketOf m).resolvedNum.toNat = m.realizedPool.toNat ∧
    (resolvedMarketOf m).resolvedDen.toNat = m.totalPosPnl.toNat ∧
    (resolvedMarketOf m).realizedPool.toNat = m.realizedPool.toNat ∧
    (resolvedMarketOf m).insFronted = 0 ∧
    (∀ c ∈ claims, resolvedPayoutOf (resolvedMarketOf m) c ≤ m.realizedPool.toNat) ∧
    (claims.map (resolvedPayoutOf (resolvedMarketOf m))).sum ≤ m.realizedPool.toNat ∧
    (∀ c ∈ claims, c ≤ m.totalPosPnl.toNat) := by
  have hlt : m.realizedPool.toNat < m.totalPosPnl.toNat := by
    rcases Nat.lt_or_ge m.realizedPool.toNat m.totalPosPnl.toNat with h | h
    · exact h
    · have h1 : m.totalPosPnl.toNat * D_PNL ≤ m.realizedPool.toNat * D_PNL :=
        Nat.mul_le_mul_right _ h
      have h2 : m.totalPosPnl.toNat ≤ m.totalPosPnl.toNat * D_PNL := by
        calc m.totalPosPnl.toNat = m.totalPosPnl.toNat * 1 := (Nat.mul_one _).symm
          _ ≤ m.totalPosPnl.toNat * D_PNL := Nat.mul_le_mul_left _ (by decide)
      omega
  have hmin : (min m.realizedPool m.totalPosPnl).toNat = m.realizedPool.toNat := by
    have hle : m.realizedPool ≤ m.totalPosPnl := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
    rw [Std.LawfulOrderLeftLeaningMin.min_eq_left _ _ hle]
  have hstep : ∀ c : Nat, resolvedPayoutOf (resolvedMarketOf m) c * m.totalPosPnl.toNat ≤
      c * m.realizedPool.toNat := by
    intro c
    show c * (min m.realizedPool m.totalPosPnl).toNat / m.totalPosPnl.toNat *
        m.totalPosPnl.toNat ≤ c * m.realizedPool.toNat
    rw [hmin]
    exact Nat.div_mul_le_self _ _
  have hmem : ∀ (cs : List Nat) (c : Nat), c ∈ cs → c ≤ cs.sum := by
    intro cs
    induction cs with
    | nil =>
      intro c hc
      simp at hc
    | cons x xs ih =>
      intro c hc
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hc with rfl | hm
      · omega
      · have h2 := ih c hm
        omega
  have hsingle : ∀ c ∈ claims, c ≤ m.totalPosPnl.toNat := fun c hc =>
    Nat.le_trans (hmem claims c hc) hsum
  have hsumT : ∀ cs : List Nat, cs.sum ≤ m.totalPosPnl.toNat →
      (cs.map (resolvedPayoutOf (resolvedMarketOf m))).sum * m.totalPosPnl.toNat ≤
        cs.sum * m.realizedPool.toNat := by
    intro cs
    induction cs with
    | nil =>
      intro _
      simp
    | cons c cs ih =>
      intro hcs
      have hcs' : c + cs.sum ≤ m.totalPosPnl.toNat := by simpa using hcs
      have ih' := ih (by omega)
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (hstep c) ih'
  have hbound : (claims.map (resolvedPayoutOf (resolvedMarketOf m))).sum ≤
      m.realizedPool.toNat := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc (claims.map (resolvedPayoutOf (resolvedMarketOf m))).sum * m.totalPosPnl.toNat
        ≤ claims.sum * m.realizedPool.toNat := hsumT claims hsum
      _ ≤ m.totalPosPnl.toNat * m.realizedPool.toNat := Nat.mul_le_mul_right _ hsum
      _ = m.realizedPool.toNat * m.totalPosPnl.toNat := Nat.mul_comm _ _
  have hper : ∀ c ∈ claims, resolvedPayoutOf (resolvedMarketOf m) c ≤
      m.realizedPool.toNat := by
    intro c hc
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc resolvedPayoutOf (resolvedMarketOf m) c * m.totalPosPnl.toNat
        ≤ c * m.realizedPool.toNat := hstep c
      _ ≤ m.totalPosPnl.toNat * m.realizedPool.toNat :=
          Nat.mul_le_mul_right _ (hsingle c hc)
      _ = m.realizedPool.toNat * m.totalPosPnl.toNat := Nat.mul_comm _ _
  exact ⟨hstatus, hoiL, hoiS, rfl, hmin, rfl, rfl, rfl, hper, hbound, hsingle⟩

/-- Concrete bridge: the exact post-state of `uncovered_settlement_counterexample`
    (status `STATUS_WINDDOWN`, `realizedPool = 0`, `totalPosPnl = 1`) reaches, after
    clearing OI and `ResolveMarket`, a resolved market with `resolvedNum = 0`, so every
    pro-rata `ClaimResolved` payout is `0 ≤ realizedPool = 0`: zero further shortfall. -/
theorem uncovered_settlement_counterexample_proRata_bridge :
    ∃ post : SvmState, ∃ _ : witnessSettle = .ok 1 post,
      (Market.read post witnessMarket).status = STATUS_WINDDOWN ∧
      (Market.read post witnessMarket).realizedPool = 0 ∧
      (Market.read post witnessMarket).totalPosPnl.toNat = 1 ∧
      (Market.read post witnessMarket).realizedPool.toNat * D_PNL <
        (Market.read post witnessMarket).totalPosPnl.toNat ∧
      ∀ claims : List Nat, claims.sum ≤ 1 →
        (claims.map (resolvedPayoutOf (resolvedMarketOf
          { Market.read post witnessMarket with oiLong := 0, oiShort := 0 }))).sum ≤ 0 ∧
        ∀ c ∈ claims, resolvedPayoutOf (resolvedMarketOf
          { Market.read post witnessMarket with oiLong := 0, oiShort := 0 }) c = 0 := by
  have obs : match witnessSettle with
      | .ok sf t => sf = 1 ∧ (Market.read t witnessMarket).status = STATUS_WINDDOWN ∧
          (Market.read t witnessMarket).realizedPool = 0 ∧
          (Market.read t witnessMarket).totalPosPnl.toNat = 1
      | .err _ _ => False := by
    change (1 : UInt64) = 1 ∧ STATUS_WINDDOWN = STATUS_WINDDOWN ∧ (0 : UInt64) = 0 ∧
      (1 : Nat) = 1
    decide
  cases hrun : witnessSettle with
  | err _ _ => simp only [hrun] at obs
  | ok sf t =>
    rw [hrun] at obs
    obtain ⟨rfl, hst, hpool, hpnl⟩ := obs
    have hshort : (Market.read t witnessMarket).realizedPool.toNat * D_PNL <
        (Market.read t witnessMarket).totalPosPnl.toNat := by
      rw [hpool, hpnl]
      decide
    refine ⟨t, rfl, hst, hpool, hpnl, hshort, fun claims hclaims => ?_⟩
    have hgen := winddown_shortfall_proRata_exit_solvent
      (m := { Market.read t witnessMarket with oiLong := 0, oiShort := 0 }) (claims := claims)
      hst rfl rfl (by
        show (Market.read t witnessMarket).realizedPool.toNat * D_PNL <
          (Market.read t witnessMarket).totalPosPnl.toNat
        exact hshort)
      (by
        show 0 < (Market.read t witnessMarket).totalPosPnl.toNat
        rw [hpnl]
        decide)
      (by
        show claims.sum ≤ (Market.read t witnessMarket).totalPosPnl.toNat
        rw [hpnl]
        exact hclaims)
    obtain ⟨_, _, _, _, hnum, _, _, _, _, hbound, _⟩ := hgen
    have hpool0 : ({ Market.read t witnessMarket with oiLong := 0, oiShort := 0 } : Market).realizedPool.toNat =
        0 := by
      have h0 : (Market.read t witnessMarket).realizedPool.toNat = 0 := by
        rw [hpool]
        rfl
      exact h0
    rw [hpool0] at hbound
    refine ⟨hbound, fun c _ => ?_⟩
    unfold resolvedPayoutOf
    rw [hnum, hpool0]
    simp

/-- Positive-pool partial-shortfall split: with `0 < realizedPool` and
    `realizedPool * D_PNL < totalPosPnl`, two claimants `a, b` with `a + b ≤ totalPosPnl`
    split the pool pro-rata (`payout_a + payout_b ≤ realizedPool`), and claimant `a`
    receives a positive payout whenever `totalPosPnl ≤ a * realizedPool`. -/
theorem winddown_shortfall_positive_pool_proRata_split {m : Market} {a b : Nat}
    (hstatus : m.status = STATUS_WINDDOWN) (hoiL : m.oiLong = 0) (hoiS : m.oiShort = 0)
    (hpool : 0 < m.realizedPool.toNat)
    (hshort : m.realizedPool.toNat * D_PNL < m.totalPosPnl.toNat)
    (hpos : 0 < m.totalPosPnl.toNat) (hsum : a + b ≤ m.totalPosPnl.toNat)
    (hposA : m.totalPosPnl.toNat ≤ a * m.realizedPool.toNat) :
    0 < (resolvedMarketOf m).realizedPool.toNat ∧
    resolvedPayoutOf (resolvedMarketOf m) a + resolvedPayoutOf (resolvedMarketOf m) b ≤
      m.realizedPool.toNat ∧
    0 < resolvedPayoutOf (resolvedMarketOf m) a := by
  have hgen := winddown_shortfall_proRata_exit_solvent hstatus hoiL hoiS hshort hpos
    (claims := [a, b]) (by simpa using hsum)
  obtain ⟨_, _, _, _, hnum, hden, _, _, _, hbound, _⟩ := hgen
  refine ⟨hpool, by simpa using hbound, ?_⟩
  show 1 ≤ resolvedPayoutOf (resolvedMarketOf m) a
  unfold resolvedPayoutOf
  rw [hnum, hden, Nat.le_div_iff_mul_le hpos]
  simpa using hposA

end Percolator.Verify.TypedPnlSolvent
