/-
  Percolator.Verify.PromiseCoreConservation
  Whole-trace safety promises of the Core model (`PromiseCoreWorld`), from `GenesisCoreWorld`:
  * `core_five_bucket_conservation`: the vault always backs user cash plus the four pools.
  * `core_vault_debits_restricted`: only the five outflow actions can lower the vault balance.
  * `core_rules_and_authorities_frozen`: market rules and authority keys never change after init.
  * `core_solvency_from_genesis`: the vault always covers total user cash, and each user's cash.
-/
import Percolator.Verify.PromiseCoreWorld

namespace Percolator.Verify.PromiseCoreConservation

open LeanSVM LeanSVM.Verify Percolator.Verify.AbstractWorld Percolator.Verify.PromiseCoreWorld

/-! ## 1. Cash sums over the registered-user list -/

/-- Updating an unregistered key leaves the cash sum alone. -/
theorem sum_put_notMem {l : List Pubkey} {f : Pubkey → Portfolio} {u : Pubkey} (p : Portfolio) (hu : u ∉ l) :
    (l.map fun x => (put f u p x).cash).sum = (l.map fun x => (f x).cash).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a ≠ u := fun h => hu (h ▸ List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, put, ha, ↓reduceIte]
    exact congrArg _ (ih fun h => hu (List.mem_cons_of_mem _ h))

/-- Replacing one registered portfolio moves the cash sum by exactly that portfolio's cash change. -/
theorem sum_put_mem {l : List Pubkey} {f : Pubkey → Portfolio} {u : Pubkey} (p : Portfolio)
    (hN : l.Nodup) (hu : u ∈ l) :
    (l.map fun x => (put f u p x).cash).sum + (f u).cash = (l.map fun x => (f x).cash).sum + p.cash := by
  induction l with
  | nil => exact absurd hu List.not_mem_nil
  | cons a t ih =>
    obtain ⟨haT, hT⟩ := List.nodup_cons.mp hN
    by_cases ha : a = u
    · subst ha
      have hTail := sum_put_notMem (f := f) p haT
      simp only [List.map_cons, List.sum_cons, put, ↓reduceIte] at hTail ⊢
      omega
    · have hIn : u ∈ t := (List.mem_cons.mp hu).resolve_left fun h => ha h.symm
      have hTail := ih hT hIn
      simp only [List.map_cons, List.sum_cons, put, ha, ↓reduceIte] at hTail ⊢
      omega

/-- A registered user's cash is one summand of the total. -/
theorem cash_le_sum {l : List Pubkey} {f : Pubkey → Portfolio} {u : Pubkey} (hu : u ∈ l) :
    (f u).cash ≤ (l.map fun x => (f x).cash).sum := by
  induction l with
  | nil => exact absurd hu List.not_mem_nil
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with rfl | hIn
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hIn) (Nat.le_add_left _ _)

/-- Closing an empty portfolio does not change the cash sum. -/
theorem sum_erase {l : List Pubkey} {f : Pubkey → Portfolio} {u : Pubkey} (h0 : (f u).cash = 0) :
    ((l.erase u).map fun x => (f x).cash).sum = (l.map fun x => (f x).cash).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a = u
    · subst ha
      simp [h0]
    · simp [ha, ih]

/-! ## 2. Five-bucket conservation -/

/-- A legal settlement keeps the invariant: what the portfolio gains, the pools and payout lose. -/
theorem settle_inv {w : CoreWorld} {u m to : Pubkey} {mk : CoreMarket} {o : Outcome} {out : Nat}
    (hI : CoreInv w) (h : SettleOk w u m mk o out) : CoreInv (w.settle u m mk o out to) := by
  have hSum := sum_put_mem (f := w.pfl) o.pfl hI.usersNodup h.registered
  have hC := hI.conserved
  have hV := h.valueConserved
  have hF := h.funded
  refine ⟨hI.usersNodup, ?_⟩
  simp only [FiveBucketConserved, CoreWorld.totalUserCash, CoreWorld.settle, CoreWorld.pay, CoreWorld.pooled]
    at hC hV ⊢
  omega

/-- Every broad action preserves the invariant. -/
theorem step_preserves_inv {a : CoreAction} {w w' : CoreWorld} (hI : CoreInv w) (h : CoreStep a w w') :
    CoreInv w' := by
  have hN := hI.usersNodup
  have hC := hI.conserved
  cases h with
  | initPortfolio u _ hNew =>
    have hSum := sum_put_notMem (f := w.pfl) ⟨0, [], none⟩ hNew
    refine ⟨List.nodup_cons.mpr ⟨hNew, hN⟩, ?_⟩
    simp only [FiveBucketConserved, CoreWorld.totalUserCash, List.map_cons, List.sum_cons, put, ↓reduceIte] at hC hSum ⊢
    omega
  | deposit s u amt hReg _ =>
    have hSum := sum_put_mem (f := w.pfl) { w.pfl u with cash := (w.pfl u).cash + amt } hN hReg
    refine ⟨hN, ?_⟩
    simp only [FiveBucketConserved, CoreWorld.totalUserCash] at hC hSum ⊢
    omega
  | withdraw s u amt _ hReg _ hCash hVault _ _ =>
    have hSum := sum_put_mem (f := w.pfl) { w.pfl u with cash := (w.pfl u).cash - amt } hN hReg
    have hLe := cash_le_sum (f := w.pfl) hReg
    refine ⟨hN, ?_⟩
    simp only [FiveBucketConserved, CoreWorld.totalUserCash, CoreWorld.pay] at hC hSum ⊢
    omega
  | trade _ _ _ _ _ _ _ _ _ _ _ hTaker hMaker _ => exact settle_inv (settle_inv hI hTaker) hMaker
  | liquidate _ _ _ _ _ _ _ _ _ hSettle => exact settle_inv hI hSettle
  | refreshLeg _ _ _ _ _ _ hSettle => exact settle_inv hI hSettle
  | clearDeadLeg _ _ _ _ _ _ hSettle => exact settle_inv hI hSettle
  | claimResolved _ _ _ _ _ _ _ hSettle => exact settle_inv hI hSettle
  | closePortfolio s u _ _ hEmpty _ =>
    have hSum := sum_erase (l := w.users) (f := w.pfl) hEmpty
    refine ⟨hN.erase u, ?_⟩
    simp only [FiveBucketConserved, CoreWorld.totalUserCash] at hC hSum ⊢
    omega
  | setDelegate s u matcher _ hReg =>
    have hSum := sum_put_mem (f := w.pfl) { w.pfl u with delegatedMatcher := matcher } hN hReg
    refine ⟨hN, ?_⟩
    simp only [FiveBucketConserved, CoreWorld.totalUserCash] at hC hSum ⊢
    omega
  | _ =>
    refine ⟨hN, ?_⟩
    simp only [FiveBucketConserved, CoreWorld.totalUserCash, CoreWorld.pay] at hC ⊢
    omega

/-- The invariant holds at every state reachable from genesis. -/
theorem reachable_inv {w : CoreWorld} (hTr : CoreTrace GenesisCoreWorld w) : CoreInv w :=
  hTr.preserves_inv (fun _ _ hI ⟨_, hStep⟩ => step_preserves_inv hI hStep) genesis_inv

/-- PROMISE: five-bucket conservation holds at every reachable state, across all broad actions. -/
theorem core_five_bucket_conservation {w : CoreWorld} (hTr : CoreTrace GenesisCoreWorld w) :
    FiveBucketConserved w := (reachable_inv hTr).conserved

/-- PROMISE: every reachable state backs total user cash, and each registered user's cash. -/
theorem core_solvency_from_genesis {w : CoreWorld} (hTr : CoreTrace GenesisCoreWorld w) :
    w.vaultBalance ≥ w.totalUserCash ∧ ∀ u, u ∈ w.users → (w.pfl u).cash ≤ w.vaultBalance := by
  have hC := core_five_bucket_conservation hTr
  simp only [FiveBucketConserved, CoreWorld.totalUserCash] at hC ⊢
  exact ⟨by omega, fun u hu => Nat.le_trans (cash_le_sum (f := w.pfl) hu) (by omega)⟩

/-! ## 3. Vault debits are restricted to the five outflow actions -/

/-- PROMISE: a step that lowers the vault balance is a withdraw, insurance withdraw, liquidation
    payout, reward claim or buffer withdraw. Deposits, trades, oracle updates never debit. -/
theorem core_vault_debits_restricted {a : CoreAction} {w w' : CoreWorld} (h : CoreStep a w w')
    (hLt : w'.vaultBalance < w.vaultBalance) : a.isOutflow = true := by
  cases h
  all_goals first
    | rfl
    | exact absurd hLt (by simp [CoreWorld.settle, CoreWorld.pay])

/-- Histories that contain no outflow action. -/
abbrev QuietTrace : CoreWorld → CoreWorld → Prop :=
  AbstractTrace fun w w' => ∃ a, a.isOutflow = false ∧ CoreStep a w w'

/-- Trace form: without an outflow action the vault balance never decreases. -/
theorem core_vault_monotone_without_outflow {w w' : CoreWorld} (hTr : QuietTrace w w') :
    w.vaultBalance ≤ w'.vaultBalance := by
  induction hTr with
  | refl => exact Nat.le_refl _
  | step _ hStep ih =>
    obtain ⟨a, hQuiet, hS⟩ := hStep
    refine Nat.le_trans ih (Nat.le_of_not_lt fun hLt => ?_)
    exact absurd (core_vault_debits_restricted hS hLt) (by simp [hQuiet])

/-! ## 4. Rules and authorities are frozen -/

/-- Step-local form of the two frozen relations. -/
def Frozen (w w' : CoreWorld) : Prop :=
  (w.dexInit = true → w'.dexInit = true) ∧
  ∀ m mk, w.markets m = some mk → ∃ mk', w'.markets m = some mk' ∧ mk'.rules = mk.rules ∧ mk'.auth = mk.auth

theorem Frozen.refl (w : CoreWorld) : Frozen w w := ⟨id, fun _ mk h => ⟨mk, h, rfl, rfl⟩⟩

theorem Frozen.trans {w₁ w₂ w₃ : CoreWorld} (h₁ : Frozen w₁ w₂) (h₂ : Frozen w₂ w₃) : Frozen w₁ w₃ :=
  ⟨fun h => h₂.1 (h₁.1 h), fun m mk h =>
    let ⟨mk₂, hm₂, hr₂, ha₂⟩ := h₁.2 m mk h
    let ⟨mk₃, hm₃, hr₃, ha₃⟩ := h₂.2 m mk₂ hm₂
    ⟨mk₃, hm₃, hr₃.trans hr₂, ha₃.trans ha₂⟩⟩

/-- Writing market `m` is frozen-safe when the slot was empty or the write keeps rules and keys. -/
theorem frozen_put {w w' : CoreWorld} {m : Pubkey} {mk' : CoreMarket} (hD : w.dexInit = true → w'.dexInit = true)
    (hM : w'.markets = put w.markets m (some mk'))
    (hOld : ∀ mk, w.markets m = some mk → mk'.rules = mk.rules ∧ mk'.auth = mk.auth) : Frozen w w' := by
  refine ⟨hD, fun m₀ mk h => ?_⟩
  by_cases hm : m₀ = m
  · subst hm
    exact ⟨mk', by simp [hM, put], hOld mk h⟩
  · exact ⟨mk, by simp [hM, put, hm, h], rfl, rfl⟩

theorem settle_frozen {w : CoreWorld} {u m to : Pubkey} {mk : CoreMarket} {o : Outcome} {out : Nat}
    (h : SettleOk w u m mk o out) : Frozen w (w.settle u m mk o out to) :=
  frozen_put id rfl fun _ h₀ => Option.some.inj (h.market.symm.trans h₀) ▸ ⟨rfl, rfl⟩

theorem step_frozen {a : CoreAction} {w w' : CoreWorld} (h : CoreStep a w w') : Frozen w w' := by
  cases h with
  | initDex _ _ => exact ⟨fun _ => rfl, fun _ mk h => ⟨mk, h, rfl, rfl⟩⟩
  | initMarket _ _ _ _ _ _ hNew => exact frozen_put id rfl fun mk h => by simp [hNew] at h
  | trade _ _ _ _ _ _ _ _ _ _ _ hTaker hMaker _ => exact (settle_frozen hTaker).trans (settle_frozen hMaker)
  | updateOracle _ _ _ _ _ hMkt => exact frozen_put id rfl fun _ h => Option.some.inj (hMkt.symm.trans h) ▸ ⟨rfl, rfl⟩
  | startWindDown _ _ _ hMkt => exact frozen_put id rfl fun _ h => Option.some.inj (hMkt.symm.trans h) ▸ ⟨rfl, rfl⟩
  | resolveMarket _ _ _ hMkt => exact frozen_put id rfl fun _ h => Option.some.inj (hMkt.symm.trans h) ▸ ⟨rfl, rfl⟩
  | liquidate _ _ _ _ _ _ _ _ _ hSettle => exact settle_frozen hSettle
  | refreshLeg _ _ _ _ _ _ hSettle => exact settle_frozen hSettle
  | clearDeadLeg _ _ _ _ _ _ hSettle => exact settle_frozen hSettle
  | claimResolved _ _ _ _ _ _ _ hSettle => exact settle_frozen hSettle
  | _ => exact Frozen.refl _

/-- PROMISE: across any history, every existing market keeps its fees, margins, oracle speed limit,
    funding cap and staleness bound (`RulesFrozen`) and its four authority keys (`AuthoritiesFrozen`). -/
theorem core_rules_and_authorities_frozen {w w' : CoreWorld} (hTr : CoreTrace w w') :
    RulesFrozen w w' ∧ AuthoritiesFrozen w w' := by
  have hF : Frozen w w' := by
    induction hTr with
    | refl => exact Frozen.refl _
    | step _ hStep ih => exact ih.trans (hStep.elim fun _ h => step_frozen h)
  exact ⟨fun m mk h => (hF.2 m mk h).imp fun _ h' => ⟨h'.1, h'.2.1⟩,
    hF.1, fun m mk h => (hF.2 m mk h).imp fun _ h' => ⟨h'.1, h'.2.2⟩⟩

end Percolator.Verify.PromiseCoreConservation

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreConservation."
