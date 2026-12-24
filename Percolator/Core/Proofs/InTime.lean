import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.Price

/-!
# 4f of the headline page: a position that is settled in time loses in full

One price update moves an index against a side by at most `ceil(contracts * step / units)`. Times the units of one
position that is at most `MOST`, because the open contracts are worth at most 100 billion dollars and the price moves by
at most 15%. No other step moves an index (`Lend.pricesMoveOnlyInAPriceUpdate`). So 1229 updates take at most
1229 times `MOST`, which is less than one booking can hold.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.InTime

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Never

/-- The most that one update takes from a position, scaled by `POS_SCALE * K_SCALE`: 15% of 100 billion dollars, and
    the rounding. -/
def MOST : Nat := 150000000000000000000000000 + MAX_RAW.toNat

/-- What `units` units lose by a fall of the index. -/
def fall (units : Nat) (a b : UInt64) : Nat := units * (a.toNat - b.toNat)

theorem fall_trans (units : Nat) (a b c : UInt64) : fall units a c ≤ fall units a b + fall units b c := by
  unfold fall
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The paying side of one update. -/
theorem down_most (units oi raw price step gain : Nat) (part : units ≤ raw) (small : raw ≤ MAX_RAW.toNat)
    (notional : oi * price ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat) (limit : step ≤ 1500)
    (within : gain ≤ price * step / 10000 * K_SCALE.toNat) :
    units * ((oi * gain + raw - 1) / raw) ≤ MOST := by
  have first : units * ((oi * gain + raw - 1) / raw) ≤ oi * gain + raw - 1 :=
    Nat.le_trans (Nat.mul_le_mul_right _ part) (Nat.mul_div_le _ _)
  have moved : gain ≤ price * 1500 := by
    rw [show K_SCALE.toNat = 10000 from rfl] at within
    exact Nat.le_trans within (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ limit))
  have worth : oi * gain ≤ oi * price * 1500 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ moved
  have all := Nat.le_trans worth (Nat.mul_le_mul_right 1500 notional)
  rw [show MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat * 1500 = 150000000000000000000000000 from by decide] at all
  unfold MOST
  omega

open Percolator.Core.Audit.Cranks in
/-- One update, for units that are part of a side. -/
theorem price_fall (d : Price) (ok : d.ok) (limits : Limits d.mkt.before) (side : UInt8) (units : Nat)
    (some : 0 < units)
    (part : units ≤ (if side = SIDE_LONG then d.mkt.before.rawBasisLong else d.mkt.before.rawBasisShort).toNat) :
    fall units (index d.mkt.before side) (index d.mkt.after side) ≤ MOST := by
  have allowed := (price_works d).mp ok
  unfold Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, move, -, -, nonneg, nonnegS, fitsL, fitsS⟩ := allowed
  obtain ⟨now, -⟩ := price_effect d ok
  obtain ⟨-, -, -, -, -, smallL, smallS, notional, -, -, -, -, -, maxMove, -⟩ := limits
  have open_ : ¬ d.empty := fun none => by
    unfold Price.empty at none
    obtain ⟨-, -, long, short⟩ := none
    rw [long, short, ite_self] at part
    exact absurd part (Nat.not_le.mpr some)
  rw [ite_eq_right open_] at move
  obtain ⟨-, near, funding⟩ := move
  have ten : K_SCALE.toNat = 10000 := rfl
  have pays : d.diff * 10000 + d.funding ≤ d.budget * 10000 := by
    rw [ten] at funding
    split at funding
    · have := funding.2
      omega
    · have := Nat.le_trans funding.2.2.2 (Nat.min_le_right _ _)
      omega
  have gain : d.gain.natAbs ≤ d.budget * K_SCALE.toNat := by
    rw [ten]
    refine Nat.le_trans ?_ pays
    unfold Price.gain Price.diff
    rw [ten]
    split <;> omega
  obtain ⟨step, limit, budget⟩ : ∃ step, step ≤ 1500 ∧ d.budget = d.mkt.before.markPrice.toNat * step / 10000 := by
    have most : d.mkt.before.maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp maxMove
    unfold Price.budget
    dsimp only
    refine ⟨_, ?_, rfl⟩
    split <;> omega
  rw [budget] at gain
  have down : ∀ oi raw : UInt64, 0 < raw.toNat → units ≤ raw.toNat → raw ≤ MAX_RAW →
      oi.toNat ≤ max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat → units * d.down oi raw ≤ MOST := by
    intro oi raw pos part small le
    unfold Price.down Price.step
    rw [ite_eq_right fun zero => by rw [zero] at pos; exact absurd pos (by decide)]
    exact down_most units _ _ _ step _ part (UInt64.le_iff_toNat_le.mp small)
      (Nat.le_trans (Nat.mul_le_mul_right _ le) notional) limit gain
  unfold index at *
  rw [now]
  unfold fall
  by_cases long : side = SIDE_LONG
  · simp only [long, ↓reduceIte] at part ⊢
    rw [UInt64.toNat_ofNat_of_lt' fitsL]
    have one := down d.mkt.before.oiLong _ (Nat.lt_of_lt_of_le some part) part smallL (Nat.le_max_left _ _)
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) one
    unfold Price.kLong at nonneg ⊢
    dsimp only at nonneg ⊢
    split <;> omega
  · simp only [long, ↓reduceIte] at part ⊢
    rw [UInt64.toNat_ofNat_of_lt' fitsS]
    have one := down d.mkt.before.oiShort _ (Nat.lt_of_lt_of_le some part) part smallS (Nat.le_max_right _ _)
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) one
    unfold Price.kShort at nonnegS ⊢
    dsimp only at nonnegS ⊢
    split <;> omega

/-- The units of one position are part of what its market counts on that side. -/
theorem part_of_side {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mem : l ∈ sided c p) : MarketOf c pid dex l.market ∧ 0 < l.rawBasis.toNat ∧
    l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (marketAt c l.market).rawBasisLong
      else (marketAt c l.market).rawBasisShort).toNat := by
  obtain ⟨mem, live⟩ := List.mem_filter.mp mem
  have live : l.side ≠ SIDE_FLAT := of_decide_eq_true live
  obtain ⟨market, -, -, sides, flat, -⟩ := (sane.2.1 p is).2.2.2 l mem
  have sums := sane.1 [p] (by simp) (by simpa using is) l.market market
  have some : 0 < l.rawBasis.toNat := Nat.pos_of_ne_zero fun zero => live (flat.mpr (UInt64.toNat_inj.mp zero))
  have here : l ∈ (positions c p).filter (·.market = l.market) := List.mem_filter.mpr ⟨mem, by simp⟩
  have one : ∀ side, l.side = side → l.rawBasis.toNat ≤ heldIn c [p] l.market (units side) := fun side eq => by
    have inside := Proofs.PortfolioMoney.le_sum (f := units side) here
    unfold heldIn
    rw [List.map_singleton, List.sum_singleton]
    rwa [show units side l = l.rawBasis.toNat from ite_eq_left eq] at inside
  refine ⟨market, some, ?_⟩
  rcases sides with zero | long | short
  · exact absurd zero live
  · rw [ite_eq_left long]
    exact Nat.le_trans (one _ long) sums.1
  · rw [ite_eq_right (by rw [short]; decide)]
    exact Nat.le_trans (one _ short) sums.2.1

/-- One step, for a position that is there before it. -/
theorem step_fall {dep : Deployment} {dex p : Pubkey} {a b : Chain} {e : TxEntry}
    (reached : Reached Percolator.Core.program dep a) (one : EntryStep dep a e b) (is : PortfolioOf a dep.progId dex p)
    {l : Rec.Leg} (mem : l ∈ sided a p) (now : MarketOf b dep.progId dex l.market) :
    fall l.rawBasis.toNat (index (marketAt a l.market) l.side) (index (marketAt b l.market) l.side) ≤
      if UpdatesPrice l.market e then MOST else 0 := by
  have sane := (reached_sane opsStep reached).2 dex
  obtain ⟨market, some, part⟩ := part_of_side sane is mem
  have limits := sane.2.2.1 _ market
  have still : (marketAt b l.market).kLong = (marketAt a l.market).kLong ∧
      (marketAt b l.market).kShort = (marketAt a l.market).kShort →
      fall l.rawBasis.toNat (index (marketAt a l.market) l.side) (index (marketAt b l.market) l.side) = 0 := by
    intro ⟨long, short⟩
    unfold fall index
    rw [long, short, Nat.sub_self, Nat.mul_zero]
  have dexIs : DexOf a dep.progId dex :=
    ((reached_numbered opsStep reached).portfolios dex p is).1
  rcases Lend.pricesMoveOnlyInAPriceUpdate dep dex l.market a b e ⟨reached, dexIs, one⟩ market now with
    same | ⟨metas, sg, data, calls, rfl, byte, -⟩
  · rw [still same.2.2]
    exact Nat.zero_le _
  have entry : dep.entrypoint = Percolator.Core.program := reached.1
  refine Pays.of_call Percolator.Core.itself (Q := fun x => x = b → fall l.rawBasis.toNat (index (marketAt a l.market) l.side)
    (index (marketAt x l.market) l.side) ≤ if UpdatesPrice l.market (.ours metas sg data calls) then MOST else 0)
    entry byte one (fun d ok _ start named _ done => ?_) rfl
  obtain ⟨st, post, ran_, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
  have count := (CheckedDispatch.exactly_ok d.fits ran_ ran).1
  let call : Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
  have fine : call.ok := ok
  obtain ⟨-, -, -, only⟩ := Cranks.price_effect call fine
  have sol : (d.committed.acctOrEmpty l.market).lamports ≠ 0 := by
    rw [done]
    exact ((opsStep dep a b metas sg data calls reached (reached_numbered opsStep reached)
      (reached_sane opsStep reached).2 one).2 dex).2.2.2 _ (.inr (.inl now))
  have after : marketAt d.committed l.market = marketAt d.after l.market := by
    unfold marketAt
    rw [d.after_acct ok (.inl sol)]
  rw [after]
  by_cases here : l.market = call.mkt.key
  · have listed : ∃ m ∈ metas, m.key = l.market := by
      refine ⟨_, ?_, here.symm⟩
      rw [← named]
      exact List.getElem_mem _
    have yes : UpdatesPrice l.market (.ours metas sg data calls) = true := by
      simp only [UpdatesPrice, decide_eq_true_eq]
      exact ⟨byte, listed⟩
    rw [yes, ite_eq_left rfl]
    have before : marketAt a l.market = call.mkt.before := by
      rw [here, ← start]
      rfl
    rw [before] at limits part ⊢
    rw [show marketAt d.after l.market = call.mkt.after from by rw [here]; rfl]
    exact price_fall call fine limits l.side _ some part
  · have same : d.after.acctOrEmpty l.market = d.c.acctOrEmpty l.market :=
      call.after_of_onlyChanges fine only fun m => here (List.mem_singleton.mp m)
    have eq : marketAt d.after l.market = marketAt a l.market := by
      unfold marketAt
      rw [same, start]
    rw [eq]
    unfold fall
    rw [Nat.sub_self, Nat.mul_zero]
    exact Nat.zero_le _

/-- After Solana removes empty accounts or time passes, the same history is still one of the program. -/
theorem reached_next {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (reached : Reached Percolator.Core.program dep a) (path : HistoryPath (EntryStep dep) a es b) :
    Reached Percolator.Core.program dep b := by
  obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
  exact ⟨entry, ne, c₀, _, fresh, path_append before path⟩

theorem unsettled_same {a b : Chain} {pid dex p : Pubkey} {l : Rec.Leg} (same : b.acctOrEmpty p = a.acctOrEmpty p)
    (is : Unsettled a pid dex p l) : Unsettled b pid dex p l := by
  unfold Unsettled PortfolioOf portfolioAt sided positions at is ⊢
  rwa [same]

/-- Along the whole way: each update takes at most `MOST`. -/
theorem path_fall {dep : Deployment} {dex p : Pubkey} {l : Rec.Leg} {a c : Chain} {es : List TxEntry}
    (path : HistoryPath (fun a e b => EntryStep dep a e b ∧ Unsettled b dep.progId dex p l) a es c)
    (reached : Reached Percolator.Core.program dep a) (is : Unsettled a dep.progId dex p l) :
    fall l.rawBasis.toNat (index (marketAt a l.market) l.side) (index (marketAt c l.market) l.side) ≤
      (es.filter (UpdatesPrice l.market)).length * MOST := by
  have market : ∀ {x : Chain}, Reached Percolator.Core.program dep x → Unsettled x dep.progId dex p l →
      MarketOf x dep.progId dex l.market := fun r u => by
    obtain ⟨isP, l', mem, same, -⟩ := u
    exact same ▸ (part_of_side ((reached_sane opsStep r).2 dex) isP mem).1
  induction path with
  | nil =>
    unfold fall
    rw [Nat.sub_self, Nat.mul_zero]
    exact Nat.zero_le _
  | @entry a b c e es one _ ih =>
    have next := reached_next reached (.entry one.1 (.nil _))
    have rest := ih next one.2
    have now := market next one.2
    obtain ⟨isP, l', mem, k, side, units, -⟩ := is
    have first := step_fall reached one.1 isP mem (k ▸ now)
    rw [k, side, units] at first
    refine Nat.le_trans (fall_trans _ _ (index (marketAt b l.market) l.side) _) ?_
    rw [List.filter_cons]
    split
    · rename_i yes
      rw [yes, ite_eq_left rfl] at first
      rw [List.length_cons, Nat.add_mul]
      omega
    · rename_i no
      rw [ite_eq_right no] at first
      omega
  | @reap a c es _ ih =>
    have next := reached_next reached (.reap (.nil _))
    have same : ∀ k, (a.acctOrEmpty k).lamports ≠ 0 →
        (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := fun k lives => by
      revert lives
      unfold Chain.acctOrEmpty reapZeroLamportAccounts
      cases get : a.accts k with
      | none => simp [get]
      | some acct =>
        intro lives
        have : acct.lamports ≠ 0 := by simpa [get] using lives
        simp [get, this]
    have lives := ((reached_sane opsStep reached).2 dex).2.2.2
    have rest := ih next (unsettled_same (same p (lives p (.inr (.inr is.1)))) is)
    have eq : marketAt (reapZeroLamportAccounts a) l.market = marketAt a l.market := by
      unfold marketAt
      rw [same _ (lives _ (.inr (.inl (market reached is))))]
    rwa [eq] at rest
  | @time a b c es slot accts _ ih =>
    have next := reached_next reached (.time slot accts (.nil _))
    have same : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k := fun k => by
      unfold Chain.acctOrEmpty
      rw [accts]
    have rest := ih next (unsettled_same (same p) is)
    have eq : marketAt b l.market = marketAt a l.market := by
      unfold marketAt
      rw [same]
    rwa [eq] at rest

/-- **4f of the headline page.** -/
theorem settledInTimeLosesInFull : SettledInTimeLosesInFull := by
  intro dep dex p c c' es _ reached is l mem settled path few
  have lost := path_fall path reached ⟨is, l, mem, rfl, rfl, rfl, rfl⟩
  rw [← settled] at lost
  have all := Nat.le_trans lost (Nat.mul_le_mul_right MOST few)
  generalize index (marketAt c' l.market) l.side = now at all ⊢
  have bound : (l.rawBasis.toNat : Int) * (l.entryK.toNat - now.toNat) ≤ (1229 * MOST : Nat) := by
    by_cases down : now.toNat ≤ l.entryK.toNat
    · rw [← Int.ofNat_sub down, ← Int.natCast_mul]
      exact Int.ofNat_le.mpr all
    · refine Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)) (Int.natCast_nonneg _)
  refine (Int.le_ediv_iff_mul_le (by decide)).mpr ?_
  have small : (1229 * MOST : Nat) ≤ Impl.Settle.most.toNat * (POS_SCALE.toNat * K_SCALE.toNat) := by decide
  have flip : (l.rawBasis.toNat : Int) * ((now.toNat : Int) - l.entryK.toNat) =
      -((l.rawBasis.toNat : Int) * (l.entryK.toNat - now.toNat)) := by
    rw [← Int.mul_neg, Int.neg_sub]
  rw [flip, Int.neg_mul]
  refine Int.neg_le_neg (Int.le_trans bound ?_)
  exact_mod_cast small

end Percolator.Core.Proofs.InTime

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.InTime.settledInTimeLosesInFull"
