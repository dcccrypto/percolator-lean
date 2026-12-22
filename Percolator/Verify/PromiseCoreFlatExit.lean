/-
  Percolator.Verify.PromiseCoreFlatExit
  The flagship promise "Can I get my cash out?" for the Core model (`PromiseCoreWorld`):
  * `flat_cash_unconditional_exit`: at every state reachable from genesis, a flat user with cash has
    one owner-signed withdraw that pays out their FULL cash. No oracle, market-status or third-party
    premise appears, so it holds with every oracle halted. Vault backing is derived from conservation.
  * `flat_cash_after_other_user_history`: after any history the user did not sign, the exit still
    exists and pays at least the starting cash.
  * Bridge: `sim_lifts_inv` carries the model INVARIANT to compiled account-database traces, GIVEN a
    refinement of each compiled step by a sequence of broad actions (a hypothesis, not proved here).
    The exit itself stays a model-level statement about the related model state. That refinement is
    the open gap G2 (`RefinesStep` undischarged). Two grounding lemmas relate the model to compiled
    code: GROUNDING 1 (five-bucket backing) holds along every vault-scoped compiled trace, by
    `PromiseCoreWaveHandlersLiq.core_wave_handlers`. GROUNDING 2 (withdraw guards) is CONDITIONAL on
    transaction bounds, the CPI policy and program-ID separation. Neither one is a wire-layer or
    end-to-end claim.
-/
import Percolator.Verify.PromiseCoreConservation
import Percolator.Verify.PromiseCoreCustodyNi
import Percolator.Verify.PromiseCoreWaveHandlersLiq

namespace Percolator.Verify.PromiseCoreFlatExit

open LeanSVM LeanSVM.Verify Percolator.Verify.AbstractWorld Percolator.Verify.PromiseCoreWorld
open Percolator.Verify.PromiseCoreConservation Percolator.Verify.PromiseCoreCustodyNi
open Percolator.Verify.TypedChainComposition

/-! ## 1. The exit step -/

/-- What a completed full exit of `u` from `w` to `w'` guarantees. -/
structure FullExit (u : Pubkey) (w w' : CoreWorld) : Prop where
  /-- One withdraw of the whole cash balance, signed by `u`. -/
  step : CoreStep (.withdraw u u (w.pfl u).cash) w w'
  /-- The full cash is paid to `u` and leaves the vault. -/
  paid : w'.paidOut u = w.paidOut u + (w.pfl u).cash
  debited : w'.vaultBalance + (w.pfl u).cash = w.vaultBalance
  emptied : (w'.pfl u).cash = 0
  /-- All global invariants survive the exit. -/
  inv : CoreInv w'
  rules : RulesFrozen w w'
  auths : AuthoritiesFrozen w w'

/-- Exit from any invariant state. The vault-backing guard is DERIVED from five-bucket conservation. -/
theorem flat_exit_of_inv {w : CoreWorld} {u : Pubkey} (hI : CoreInv w) (hReg : u ∈ w.users)
    (hFlat : (w.pfl u).Flat) (hPos : 0 < (w.pfl u).cash) : ∃ w', FullExit u w w' := by
  have hLegs := flat_legs_nil hFlat
  have hBacked : (w.pfl u).cash ≤ w.vaultBalance := by
    have hC := hI.conserved
    have hLe := cash_le_sum (f := w.pfl) hReg
    simp only [FiveBucketConserved, CoreWorld.totalUserCash] at hC
    omega
  have hStep : CoreStep (.withdraw u u (w.pfl u).cash) w _ :=
    .withdraw u u (w.pfl u).cash rfl hReg hPos (Nat.le_refl _) hBacked
      (by simp [Portfolio.imReq, hLegs]) (fun l hl => absurd hl (by simp [hLegs]))
  have hFrozen := core_rules_and_authorities_frozen (.step (.refl w) ⟨_, hStep⟩)
  refine ⟨_, hStep, ?_, ?_, ?_, step_preserves_inv hI hStep, hFrozen.1, hFrozen.2⟩
  · simp [CoreWorld.pay, put]
  · simp only [CoreWorld.pay]
    omega
  · simp [put]

/-- PROMISE: from ANY state reachable from genesis, a registered flat user (`openPositions = 0`,
    `lockedMm = 0`, `delegatedMatcher = none`) with `cash > 0` has a single signed withdraw that
    succeeds and pays their full cash, preserving every global invariant. There is no oracle
    premise: the exit exists even when every oracle is halted or stale. -/
theorem flat_cash_unconditional_exit {w : CoreWorld} {u : Pubkey} (hTr : CoreTrace GenesisCoreWorld w)
    (hReg : u ∈ w.users) (hFlat : (w.pfl u).Flat) (hPos : 0 < (w.pfl u).cash) : ∃ w', FullExit u w w' :=
  flat_exit_of_inv (reachable_inv hTr) hReg hFlat hPos

/-- PROMISE: start at a reachable state where `u` is flat with cash. After ANY history of actions
    not signed by `u` (other users, keepers, authorities, time passing), `u` can still exit in one
    signed transaction, and the payout is at least the starting cash. -/
theorem flat_cash_after_other_user_history {w₀ w : CoreWorld} {u : Pubkey}
    (hTr₀ : CoreTrace GenesisCoreWorld w₀) (hReg : u ∈ w₀.users) (hFlat : (w₀.pfl u).Flat)
    (hPos : 0 < (w₀.pfl u).cash) (hOthers : OtherUsersTrace u w₀ w) :
    ∃ w', FullExit u w w' ∧ w.paidOut u + (w₀.pfl u).cash ≤ w'.paidOut u := by
  obtain ⟨hReg', hFlat', hCash⟩ := other_users_cannot_reduce_flat_cash hOthers hReg hFlat
  have hI : CoreInv w :=
    hOthers.toCoreTrace.preserves_inv (fun _ _ hI ⟨_, hS⟩ => step_preserves_inv hI hS) (reachable_inv hTr₀)
  obtain ⟨w', hExit⟩ := flat_exit_of_inv hI hReg' hFlat' (Nat.lt_of_lt_of_le hPos hCash)
  exact ⟨w', hExit, by simp only [hExit.paid, Nat.add_le_add_iff_left, hCash]⟩

/-! ## 2. Non-vacuity: a reachable total oracle outage with a successful flat exit -/

private def alice : Pubkey := ⟨1, 0, 0, 0⟩
private def mkt : Pubkey := ⟨3, 0, 0, 0⟩

/-- Init, create a market, deposit 100, then 1000 slots pass with no oracle update. The only market
    is stale (a total outage), and Alice still exits with her full 100. -/
theorem outage_exit_witness : ∃ w w', CoreTrace GenesisCoreWorld w ∧
    (∃ mk, w.markets mkt = some mk ∧ ¬ w.Fresh mk) ∧ FullExit alice w w' ∧ w'.paidOut alice = 100 := by
  have hTr : CoreTrace GenesisCoreWorld _ := .step (.step (.step (.step (.step (.refl _)
    ⟨_, .initDex alice rfl⟩)
    ⟨_, .initMarket alice mkt ⟨10, 500, 250, 100, 50, 150⟩ ⟨alice, alice, alice, alice⟩ 100 rfl rfl⟩)
    ⟨_, .initPortfolio alice rfl (by decide)⟩)
    ⟨_, .deposit alice alice 100 (by decide) (by decide)⟩) ⟨_, .externalNoise 1000 0⟩
  obtain ⟨w', hExit⟩ := flat_cash_unconditional_exit (u := alice) hTr (by decide) ⟨rfl, rfl, rfl⟩ (by decide)
  exact ⟨_, w', hTr, ⟨_, rfl, (by decide : ¬ (1000 : Nat) ≤ 0 + 150)⟩, hExit, hExit.paid⟩

/-! ## 3. Bridge to compiled account-database traces -/

/-- A compiled Agave trace of the Core program is an `AbstractTrace` of its raw steps. -/
theorem agaveTrace_abstract (tw : TypedWorld) {c₀ c : AccountDb} (tr : tw.AgaveTrace c₀ c) :
    AbstractTrace (fun c c' => ∃ sg, tw.Step c c' sg) c₀ c := by
  induction tr with
  | refl => exact .refl _
  | step _ hS ih => exact .step ih ⟨_, hS⟩

/-- BRIDGE (conditional): let `R` relate account databases to model states, and assume every raw
    compiled step of the Core program is simulated by a finite sequence of broad actions (one
    transaction may settle several markets). Then every compiled Agave trace from a genesis-related
    database ends in a database whose related MODEL state satisfies the invariant, and in that model
    state every flat user with cash has the one-step full exit. The refinement hypothesis is the open
    obligation: no concrete `R` is built here, and exit existence for compiled code is not claimed.
    The result is only as strong as `R` is faithful. A stuttering `R` (for example one that relates
    every database to `GenesisCoreWorld`) satisfies `hSim` and makes the conclusion say nothing about
    `c`. Discharging gap G2 (`RefinesStep`, open) must rule that out by building `R` as a concrete
    account correspondence between `c` and `w`. Nothing in this file does so. -/
theorem flat_exit_lifts_to_compiled (tw : TypedWorld) {R : AccountDb → CoreWorld → Prop}
    (hSim : RefinesStep R (fun c c' => ∃ sg, tw.Step c c' sg) CoreTrace)
    {c₀ c : AccountDb} (hR₀ : R c₀ GenesisCoreWorld) (tr : tw.AgaveTrace c₀ c) :
    ∃ w, R c w ∧ CoreInv w ∧
      ∀ u, u ∈ w.users → (w.pfl u).Flat → 0 < (w.pfl u).cash → ∃ w', FullExit u w w' := by
  obtain ⟨w, hR, hI⟩ := sim_lifts_inv hSim
    (fun _ _ hI hTr => hTr.preserves_inv (fun _ _ hI ⟨_, hS⟩ => step_preserves_inv hI hS) hI)
    hR₀ genesis_inv (agaveTrace_abstract tw tr)
  exact ⟨w, hR, hI, fun u hReg hFlat hPos => flat_exit_of_inv hI hReg hFlat hPos⟩

/-- GROUNDING 1 (no handler hypothesis, by `core_wave_handlers`): along any vault-scoped compiled Agave trace
    from a database satisfying `tw.Inv`, the compiled chain invariant yields the five-bucket shape: the SPL
    vault balance covers capital + insurance + residual + rewards + buffer of the `Dex`. -/
theorem compiled_trace_backs_five_buckets {tw : TypedWorld} {c₀ c : AccountDb} {tr : tw.AgaveTrace c₀ c}
    (hScope : VaultScopedTrace tw tr) (h₀ : tw.Inv c₀) : tw.splBal c ≥ tw.liabilities c := by
  have hL := TypedWorld.inv_ledger (programAgaveTrace_preserves_globalInv
    (PromiseCoreWaveHandlersLiq.core_wave_handlers tw) hScope h₀).1
  omega

/-- GROUNDING 2 (conditional): REQUIRES the transaction bounds `AgaveTxBounds`, the CPI policy
    `CpiPolicyAgave pid hCpi` and program-ID separation `pid ≠ splToken2022ProgId`. Under these, a
    successful compiled `handleWithdrawCollateral` enforced at least the owner, amount and margin guards
    of the model's `withdraw` step: the portfolio owner signed, the amount is positive and within
    capital, and `totalIm ≤ capital - amount + totalLockedMm`. This is "success implies guards", not
    existence of a successful withdrawal. (The open-leg freshness check `SiblingsFresh` is not restated.) -/
theorem compiled_withdraw_guards_match_model {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (funds : ExitViewAuto.TransferFunds c metas)
    (h : Percolator.Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix pid 7,
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).owner ∈ signers ∧ 0 < byteArrayReadU64 ix 1 ∧
      byteArrayReadU64 ix 1 ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - (byteArrayReadU64 ix 1).toNat +
          (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat := by
  obtain ⟨b, hAuth, _, hOwner, hPos, hCap, hMargin, _⟩ :=
    AbstractVaultSpecs.handleWithdrawCollateral_spec hB hPol hNe22 funds h
  exact ⟨b, hOwner ▸ hAuth.signer, hPos, hCap, hMargin⟩

end Percolator.Verify.PromiseCoreFlatExit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreFlatExit."
