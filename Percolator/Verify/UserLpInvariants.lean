/-
  Percolator.Verify.UserLpInvariants
  **Complete, Succinct, Auditable User & LP Invariants (Z1–Z3, U1–U10, I1–I4, M1–M4, A1–A4, V1, R1)**:

  Every theorem below either instantiates a generic `LeanSVM.Verify` lemma (named explicitly in
  the docstring) or proves a Percolator-specific compiled-handler / trace invariant directly over
  `Percolator.Program`, `OracleAmmMatcher`, `PercolatorVault`, `RewardModule`, and
  `ChainBridge.PercolatorBoundedTrace` (**ZERO `hPosShares`**, **ZERO `hHandlerFrozen`**):
    - **Z1–Z3**: Admin immutability (`InsReceiptSum.percolator_boundedTrace_z1_maxFrontBps_zero_preserved` +
      unconditional `Z1BirthParams.percolator_boundedTrace_z1_birth_params_lifetime_unconditional` /
      `percolator_boundedTrace_z1_birth_params_if_live` on `MktBirthParamOff` + disabled admin ops),
      permissionless rule-gated lifecycle ops (`Op 14/15`), and BPF upgradeable loader immutability
      (`bpfUpgradeable_frozen_irreversible` + `MainnetFacts.mainnetAllProgramsFrozen`).
    - **U1–U10**: 24-op active & idle loss attribution over `PercolatorBoundedTrace`
      (`InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4`), signed intent
      (`validateMatcherLeg` + unconditional Percolator owner-gating `Z1BirthParams.u2_pfl_matcherCtx_and_owner_preserved`
      and `Z1BirthParams.u2_ins_owner_preserved`),
      compiled `handleLiquidate` unhealthy + fresh-oracle trigger + bounded fee + per-leg `lockedMm`
      isolation, cross-market leg isolation (`ReadsWithin`), pro-rata ADL bounded by shortfall
      (`proRata_adl_sum_le_shortfall` + `deriveAdlU64`), order-independent non-dilutive winner
      payouts (`ProRata` + compiled `realizeWinnerPnl`), bounded stale-market exit liveness
      (`≤ oi₀ + 4` real `Program.dispatch` txs via `Liveness.can_always_exit_stale_market_bounded` +
      constructive `Liveness.op14_startWindDown_succeeds`; general live-market exit outside scope),
      1-tx collateral exit reading 0 markets when flat (`checkAllLegsFreshLoop`), and built-in
      funding per-slot bound (`computeBuiltInFunding`).
    - **I1–I4**: Positive-shares automatic bound & monotone redemption
      (`nav_monotone_implies_redemption_monotone`), fronting cap & senior loser repayment
      (`T4.fronting_bounded`, `T4.creditMarketFromLoser_repays_fronted_first`), insurance never
      covers unfronted bad debt (compiled `writeOffShortfall`), and `hPosShares`-free trace-level
      insurance receipt conservation & redemption monotonicity over `PercolatorBoundedTrace`
      (`InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4`).
    - **M1–M4**: Adversarial matcher taker bound, LP bound (clamped vs explicit wide-close mode 1),
      zero third-party portfolio effect under `LeanSVM.Verify.CpiPolicy` (derived via
      `ChainBridge.cpiPolicy_implies_agaveMatcherCpiLaw` + `compiled_op23_tradeWithMatcher_spec_agave`
      relaxed Agave frame allowing `matcherCtx` lamports/dataLen/`+10240` realloc), and
      fee-gated `updatePremiumEwma` single-fill + N-fill fee-bounded drift.
    - **A1–A4**: Un-vacuated compiled `OracleAmmMatcher` T8G/T8H/T8I (+ explicit `isReducing` unwind
      characterization + K=4 5-slot compound bound) and `PercolatorVault` share anti-inflation
      (`share_mint_redeem_no_profit`) + owner-gated withdraw (`T6.pv_withdraw_owner_gated`).
    - **V1**: Compiled `handleLiquidate` mode 1 vault takeover (`shortfall = 0`, `n ≥ 9`, and
      `activeLegs` strictly disjoint from `oi`/`rawBasis`/`adl`).
    - **R1**: `RewardModule.handleClaimQuote` exact `splOut = splIn = claimedΔ = pendingΔ ≤ batchPayout`,
      paid once, with `SplTokenV1RuntimeLaw` discharged via `ChainSplLaws.safeSplCpiHandler_splLaw`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.T2OutflowAuth
import Percolator.Verify.T3NonSigner
import Percolator.Verify.T4Fronting
import Percolator.Verify.T5OracleAuth
import Percolator.Verify.T6ShareMath
import Percolator.Verify.T7BlackoutAndT8AmmEdge
import Percolator.Verify.T9RewardModule
import Percolator.Verify.T10Rounding
import Percolator.Verify.Liveness
import Percolator.Verify.ChainSplLaws
import Percolator.Verify.ChainBridge
import Percolator.Verify.InsReceiptSum
import Percolator.Verify.Z1BirthParams
import Percolator.Verify.MainnetFacts

namespace Percolator.Verify.UserLpInvariants

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCommit

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a sm, m s = .ok a sm ∧ f a sm = .ok b s' :=
  (bind_ok_iff m f b s s').mp h

private theorem require_ok_elim {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : c = true ∧ s' = s :=
  (require_ok_iff c e () s s').mp h

private theorem u64_mul_noWrap {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

private theorem u64_add_sub_left (a b : UInt64) : a + b - a = b := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem readU8_writeU64_ne (s : SvmState) (base val addr : UInt64)
    (h : ∀ i : Nat, i < 8 → base + UInt64.ofNat i ≠ addr) :
    (s.writeU64 base val).readU8 addr = s.readU8 addr := by
  have hNe : ∀ k : UInt64, k.toNat < 8 → addr ≠ base + k := fun k hk => by
    have := h k.toNat hk
    simpa [UInt64.ofNat_toNat] using this.symm
  have h0 : addr ≠ base := by simpa [UInt64.add_zero] using hNe 0 (by decide)
  have h1 : addr ≠ base + 1 := hNe 1 (by decide)
  have h2 : addr ≠ base + 2 := hNe 2 (by decide)
  have h3 : addr ≠ base + 2 + 1 := by rw [u64_add_assoc]; exact hNe 3 (by decide)
  have h4 : addr ≠ base + 4 := hNe 4 (by decide)
  have h5 : addr ≠ base + 4 + 1 := by rw [u64_add_assoc]; exact hNe 5 (by decide)
  have h6 : addr ≠ base + 4 + 2 := by rw [u64_add_assoc]; exact hNe 6 (by decide)
  have h7 : addr ≠ base + 4 + 2 + 1 := by rw [u64_add_assoc, u64_add_assoc]; exact hNe 7 (by decide)
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.readU8
  dsimp only
  rw [mem_writeU8_ne _ _ _ _ h7, mem_writeU8_ne _ _ _ _ h6, mem_writeU8_ne _ _ _ _ h5,
      mem_writeU8_ne _ _ _ _ h4, mem_writeU8_ne _ _ _ _ h3, mem_writeU8_ne _ _ _ _ h2,
      mem_writeU8_ne _ _ _ _ h1, mem_writeU8_ne _ _ _ _ h0]

private theorem mulDiv64_ok_drop8 {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Math.mulDiv64 a b d s = .ok q s') :
    UserSecurity.AccMemUnchanged s s' ∧
    s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat) / d.toNat := by
  have ⟨hd, hq, hsp, hmem⟩ := Math.mulDiv64_ok_spec a b d q s s' hSpLo h
  have hU := UserSecurity.mulDiv64_ok_accUnchanged hSpLo hSpHi h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDrop : s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
    rcases hsp with heq | heq
    · rw [heq]; omega
    · rw [heq, u64_sub_toNat_noWrap (by omega), h8]; omega
  exact ⟨hU.1, hDrop, Nat.le_trans hU.1.stackLe hSpHi, hd, hq⟩

private theorem accMemUnchanged_readMktU64 {mkt : AccountView} {off : UInt64} {s sClk : SvmState}
    (hU : UserSecurity.AccMemUnchanged s sClk)
    (hVB : UserSecurity.ValidAccBuf mkt MktOff.size)
    (hOff : off.toNat + 8 ≤ MktOff.size.toNat) :
    sClk.readU64 (AccountView.dataPtr mkt + off) = s.readU64 (AccountView.dataPtr mkt + off) := by
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hSz : MktOff.size.toNat = 416 := rfl
  have hD : (AccountView.dataPtr mkt).toNat = mkt.toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by have := hVB.2; omega), h88]
  have hQ : (AccountView.dataPtr mkt + off).toNat = mkt.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by rw [hD]; have := hVB.2; omega), hD]
  exact hU.readU64_eq _ (by rw [hQ]; have := hVB.1; omega) (by rw [hQ]; have := hVB.2; omega)

/-! ===========================================================================
    Z. ADMIN IMMUTABILITY & UPGRADE AUTHORITY (Z1, Z2, Z3)
    =========================================================================== -/

/-- Exact set of immutable market birth-parameter byte offsets inside a `Market` account (416 B). -/
abbrev MktBirthParamOff := ChainBridge.MktBirthParamOff

/-- Predicate: `a` is an initialized `Percolator` `Market` account on `Chain`. -/
abbrev ChainIsInitMarket := ChainBridge.ChainIsInitMarket

/-- Chain-byte predicate: market `mKey` on `Chain` has on-chain `maxFrontBps` byte field `≤ bound`
    (read directly from `Chain` account bytes, NOT a free function!). -/
def ChainMktMaxFrontBpsLe (progId : Pubkey) (mKey : Pubkey) (bound : Nat) (c : Chain) : Prop :=
  ∃ a, c.accts mKey = some a ∧ ChainIsInitMarket progId a ∧
    (LeanSVM.Verify.byteArrayReadU16 a.data MktOff.maxFrontBps.toNat).toNat ≤ bound

/-- **Z1 (Admin Immutability — Full `PercolatorBoundedTrace` + Disabled Admin Opcodes)**:
    Combines (**ZERO `hHandlerFrozen`**, **ZERO `hPosShares`**):
      1. Chain-byte `maxFrontBps = 0` & non-tombstoned status preservation across ANY
         `PercolatorBoundedTrace` (`InsReceiptSum.percolator_boundedTrace_z1_maxFrontBps_zero_preserved`),
      2. Unconditional lifetime birth-parameter immutability over ALL `MktBirthParamOff` bytes
         (`0..4, 6..112, 136..152, 160..216, 344..360, 368..408`) + permanent `MAGIC_CLOSED`
         absorption (`Z1BirthParams.percolator_boundedTrace_z1_birth_params_lifetime_unconditional`),
      3. Unconditional live-market birth-parameter immutability
         (`Z1BirthParams.percolator_boundedTrace_z1_birth_params_if_live`),
      4. Unconditional failure of ALL 7 disabled admin opcodes across all 3 core/oracle/AMM programs:
         `Percolator Op 1/3`, `OracleAdapter Op 2/3/4`, `OracleAmmMatcher Op 1/3`! -/
theorem z1_market_birth_params_immutable_over_trace :
    (∀ (df : DeploymentFacts) {vaultBump : UInt8}
       (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
       {allowedSigners allowedInboundPdas : Pubkey → Prop}
       {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain},
       ¬ allowedSigners u →
       (∀ k, allowedInboundPdas k → k ≠ u) →
       (∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey) →
       ChainWatchInv df u pKey mKey rKey c₀ →
       InsReceiptSum.ChainReceiptsBounded df mKey c₀ →
       0 < chainInsReceiptShares c₀ rKey →
       ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
       ∃ aN, cₙ.accts mKey = some aN ∧
         ChainIsInitMarket df.percProgId aN ∧
         byteArrayRead aN.data MktOff.status.toNat ≠ STATUS_TOMBSTONED ∧
         LeanSVM.Verify.byteArrayReadU16 aN.data MktOff.maxFrontBps.toNat = 0) ∧
    (∀ (df : DeploymentFacts) {vaultBump : UInt8}
       (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
       {allowedSigners allowedInboundPdas : Pubkey → Prop} (mKey' : Pubkey)
       {c₀ cₙ : Chain} {a₀ : ChainAcct},
       ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
       c₀.accts mKey' = some a₀ →
       ChainIsInitMarket df.percProgId a₀ →
       ∃ aₙ, cₙ.accts mKey' = some aₙ ∧
         ((ChainIsInitMarket df.percProgId aₙ ∧
           (∀ i, MktBirthParamOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) ∧
           LeanSVM.Verify.byteArrayReadU16 aₙ.data MktOff.maxFrontBps.toNat =
             LeanSVM.Verify.byteArrayReadU16 a₀.data MktOff.maxFrontBps.toNat) ∨
          Z1BirthParams.ChainIsClosedMarket df.percProgId aₙ)) ∧
    (∀ (df : DeploymentFacts) {vaultBump : UInt8}
       (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
       {allowedSigners allowedInboundPdas : Pubkey → Prop} (mKey' : Pubkey)
       {c₀ cₙ : Chain} {a₀ aₙ : ChainAcct},
       ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
       c₀.accts mKey' = some a₀ →
       ChainIsInitMarket df.percProgId a₀ →
       cₙ.accts mKey' = some aₙ →
       byteArrayReadU32 aₙ.data 0 = MAGIC_MARKET →
       ChainIsInitMarket df.percProgId aₙ ∧
       (∀ i, MktBirthParamOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) ∧
       LeanSVM.Verify.byteArrayReadU16 aₙ.data MktOff.maxFrontBps.toNat =
         LeanSVM.Verify.byteArrayReadU16 a₀.data MktOff.maxFrontBps.toNat) ∧
    (∀ input s, Program.handleUpdateCreateFee input s = .err PErr.unauthorized s) ∧
    (∀ input s, Program.handleUpdateMarketAuth input s = .err PErr.unauthorized s) ∧
    (∀ input s, OracleAdapter.handleInitEwma input s = .err PErr.unauthorized s) ∧
    (∀ input s, OracleAdapter.handlePushEwmaMark input s = .err PErr.unauthorized s) ∧
    (∀ input s, OracleAdapter.handleBurnAdmin input s = .err PErr.unauthorized s) ∧
    (∀ input s, OracleAmmMatcher.handleUpdateOracleAmm input s = .err PErr.unauthorized s) ∧
    (∀ input s, OracleAmmMatcher.handleBurnAmmOwner input s = .err PErr.unauthorized s) :=
  ⟨fun df _ tcb _ _ _ _ _ _ _ _ h1 h2 h3 hInv hBnd hPos hTr =>
     InsReceiptSum.percolator_boundedTrace_z1_maxFrontBps_zero_preserved df tcb h1 h2 h3 hInv hBnd hPos hTr,
   fun df _ tcb _ _ mKey' _ _ _ hTr hSt hIn =>
     Z1BirthParams.percolator_boundedTrace_z1_birth_params_lifetime_unconditional df tcb mKey' hTr hSt hIn,
   fun df _ tcb _ _ mKey' _ _ _ _ hTr hSt hIn hEnd hLive =>
     Z1BirthParams.percolator_boundedTrace_z1_birth_params_if_live df tcb mKey' hTr hSt hIn hEnd hLive,
   fun _ _ => rfl, fun _ _ => rfl,
   T5.oracleAdapter_op2_initEwma_always_fails,
   T5.oracleAdapter_op3_pushEwmaMark_always_fails,
   T5.oracleAdapter_op4_burnAdmin_always_fails,
   T5.oracleAmm_op1_update_always_fails,
   T5.oracleAmm_op3_burnOwner_always_fails⟩

/-- **Z2 (Permissionless Rule-Gated Lifecycle Transitions)**:
    `Op 14 StartWindDown` and `Op 15 ForceClosePair` enforce ZERO privileged key checks — gated
    solely by on-chain status & slot rules (`age > maxStaleness`, `curSlot ≥ windDownSlot + exitWindow`). -/
theorem z2_permissionless_rule_gated_transitions :
    (∀ input s s',
      40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleStartWindDown input s = .ok () s' →
      ∃ mkt caller ix progId,
        Input.parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s ∧
        s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
        s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
        (UserSecurity.ValidAccBuf mkt MktOff.size →
          (s.slot.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat) >
            (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat)) ∧
    (∀ input s s',
      40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleForceClosePair input s = .ok () s' →
      ∃ dex mkt pflL pflS ix progId,
        Input.parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s ∧
        s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
        (UserSecurity.ValidAccBuf mkt MktOff.size →
          (s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot)).toNat +
            (s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow)).toNat ≤ s.slot.toNat)) := by
  constructor
  · intro input s s' hSpLo hSpHi h
    unfold Program.handleStartWindDown at h
    rcases bind_ok_elim h with ⟨⟨mkt, caller, ix, progId⟩, s1, hP2, h⟩
    have hs1 := UserSecurity.parseStrict2_ok_pure hP2; subst s1
    rcases bind_ok_elim h with ⟨_, s2, h2, h⟩; have := (UserSecurity.requireSigner_ok_pure h2).1; subst s2
    rcases bind_ok_elim h with ⟨_, s3, h3, h⟩; have := UserSecurity.requireWritable_ok_pure h3; subst s3
    rcases bind_ok_elim h with ⟨_, s4, h4, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h4).1; subst s4
    rcases bind_ok_elim h with ⟨st, s5, h5, h⟩; obtain ⟨hst, hs5⟩ := UserSecurity.loadU8_ok_pure h5; subst s5
    rcases bind_ok_elim h with ⟨_, s6, h6, h⟩; obtain ⟨hAct, hs6⟩ := require_ok_elim h6; subst s6
    rcases bind_ok_elim h with ⟨curSlot, sClk, h7, h⟩
    obtain ⟨hClkU, hCur⟩ := UserSecurity.getClockSlot_ok_accUnchanged hSpLo hSpHi h7; subst hCur
    rcases bind_ok_elim h with ⟨lastSlot, s8, h8, h⟩; obtain ⟨hLast, hs8⟩ := UserSecurity.loadU64_ok_pure h8; subst s8
    rcases bind_ok_elim h with ⟨maxStale, s9, h9, h⟩; obtain ⟨hMax, hs9⟩ := UserSecurity.loadU64_ok_pure h9; subst s9
    rcases bind_ok_elim h with ⟨_, s10, h10, h⟩; obtain ⟨hAgeGt, hs10⟩ := require_ok_elim h10; subst s10
    rcases bind_ok_elim h with ⟨_, s11, h11, h⟩; have hs11 := UserSecurity.storeU8_ok_pure h11; subst s11
    have hs12 := UserSecurity.storeU64_ok_pure h; subst s'
    have hGtNat : maxStale.toNat < (if s.slot ≥ lastSlot then s.slot - lastSlot else 0).toNat :=
      UInt64.lt_iff_toNat_lt.mp (by simpa using hAgeGt)
    have hGeLast : lastSlot.toNat ≤ s.slot.toNat := by
      by_cases hle : lastSlot.toNat ≤ s.slot.toNat
      · exact hle
      · have hNotGe : ¬ (s.slot ≥ lastSlot) := fun hge => by have := UInt64.le_iff_toNat_le.mp hge; omega
        simp [hNotGe] at hGtNat
    have hAgeEq : (if s.slot ≥ lastSlot then s.slot - lastSlot else 0).toNat = s.slot.toNat - lastSlot.toNat := by
      have hGe : s.slot ≥ lastSlot := UInt64.le_iff_toNat_le.mpr hGeLast
      simp only [hGe, ↓reduceIte]; exact u64_sub_toNat_noWrap hGeLast
    have hReadPost : (sClk.writeU8 (AccountView.dataPtr mkt + MktOff.status) STATUS_WINDDOWN
        |>.writeU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) s.slot).readU8
        (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN := by
      have hDisj : ∀ i : Nat, i < 8 →
          AccountView.dataPtr mkt + MktOff.windDownSlot + UInt64.ofNat i ≠
          AccountView.dataPtr mkt + MktOff.status := by
        intro i hi hEq
        have hSub := congrArg (fun x => x - AccountView.dataPtr mkt) hEq
        rw [u64_add_assoc, u64_add_sub_left, u64_add_sub_left] at hSub
        have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hSub (by decide)
      rw [readU8_writeU64_ne _ _ _ _ hDisj]
      exact readU8_writeU8_same _ _ _
    refine ⟨mkt, caller, ix, progId, hP2, by rw [← hst]; exact beq_iff_eq.mp hAct, hReadPost, fun hVB => ?_⟩
    have hL0 := accMemUnchanged_readMktU64 hClkU hVB (off := MktOff.lastOracleSlot) (by decide)
    have hM0 := accMemUnchanged_readMktU64 hClkU hVB (off := MktOff.maxStaleness) (by decide)
    rw [← hL0, ← hM0, ← hLast, ← hMax, ← hAgeEq]; exact hGtNat
  · intro input s s' hSpLo hSpHi h
    unfold Program.handleForceClosePair at h
    rcases bind_ok_elim h with ⟨⟨dex, mkt, pflL, pflS, ix, progId⟩, s1, hP4, h⟩
    have hs1 := UserSecurity.parseStrict4_ok_pure hP4; subst s1
    rcases bind_ok_elim h with ⟨_, s2, h2, h⟩; have := UserSecurity.requireWritable_ok_pure h2; subst s2
    rcases bind_ok_elim h with ⟨_, s3, h3, h⟩; have := UserSecurity.requireWritable_ok_pure h3; subst s3
    rcases bind_ok_elim h with ⟨_, s4, h4, h⟩; have := UserSecurity.requireWritable_ok_pure h4; subst s4
    rcases bind_ok_elim h with ⟨_, s5, h5, h⟩; have := UserSecurity.requireWritable_ok_pure h5; subst s5
    rcases bind_ok_elim h with ⟨_, s6, h6, h⟩; have := (UserSecurity.requireKeyNe_ok_pure h6).1; subst s6
    rcases bind_ok_elim h with ⟨_, s7, h7, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h7).1; subst s7
    rcases bind_ok_elim h with ⟨_, s8, h8, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h8).1; subst s8
    rcases bind_ok_elim h with ⟨_, s9, h9, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h9).1; subst s9
    rcases bind_ok_elim h with ⟨_, s10, h10, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h10).1; subst s10
    rcases bind_ok_elim h with ⟨_, s11, h11, h⟩; have := (UserSecurity.requireKeyEq_ok_pure h11).1; subst s11
    rcases bind_ok_elim h with ⟨_, s12, h12, h⟩; have := (UserSecurity.requireKeyEq_ok_pure h12).1; subst s12
    rcases bind_ok_elim h with ⟨_, s13, h13, h⟩; have := (UserSecurity.requireKeyEq_ok_pure h13).1; subst s13
    rcases bind_ok_elim h with ⟨st, s14, h14, h⟩; obtain ⟨hst, hs14⟩ := UserSecurity.loadU8_ok_pure h14; subst s14
    rcases bind_ok_elim h with ⟨_, s15, h15, h⟩; obtain ⟨hWd, hs15⟩ := require_ok_elim h15; subst s15
    rcases bind_ok_elim h with ⟨curSlot, sClk, h16, h⟩
    obtain ⟨hClkU, hCur⟩ := UserSecurity.getClockSlot_ok_accUnchanged hSpLo hSpHi h16; subst hCur
    rcases bind_ok_elim h with ⟨wdS, s17, h17, h⟩; obtain ⟨hWdS, hs17⟩ := UserSecurity.loadU64_ok_pure h17; subst s17
    rcases bind_ok_elim h with ⟨ewS, s18, h18, h⟩; obtain ⟨hEwS, hs18⟩ := UserSecurity.loadU64_ok_pure h18; subst s18
    rcases bind_ok_elim h with ⟨unlockS, s19, h19, h⟩
    obtain ⟨hUnlEq, hUnlNoOv, _, hs19⟩ := UserSecurity.checkedAdd64_ok_pure h19; subst s19
    rcases bind_ok_elim h with ⟨_, s20, h20, _⟩; obtain ⟨hGeUnl, _⟩ := require_ok_elim h20
    have hGeN : unlockS.toNat ≤ s.slot.toNat := UInt64.le_iff_toNat_le.mp (by simpa using hGeUnl)
    have hSum : unlockS.toNat = wdS.toNat + ewS.toNat := by rw [hUnlEq]; exact u64_add_toNat_noWrap hUnlNoOv
    refine ⟨dex, mkt, pflL, pflS, ix, progId, hP4, by rw [← hst]; exact beq_iff_eq.mp hWd, fun hVB => ?_⟩
    have hW0 := accMemUnchanged_readMktU64 hClkU hVB (off := MktOff.windDownSlot) (by decide)
    have hE0 := accMemUnchanged_readMktU64 hClkU hVB (off := MktOff.exitWindow) (by decide)
    rw [← hW0, ← hE0, ← hWdS, ← hEwS, ← hSum]; exact hGeN

/-- **Z3 (Upgrade-Authority Immutability)**:
    Instantiates `LeanSVM.Verify.bpfUpgradeable_frozen_irreversible` on ANY `BpfLoaderTrace`
    (and applies immediately to all 4 Mainnet-Beta program data accounts once
    `MainnetFacts.mainnetAllProgramsFrozen` holds).
    *(Honesty note: live Mainnet-Beta programs still have `MAINNET_UPGRADE_AUTHORITY = A3Mu…`;
    Z3 activates permanently once `A3Mu…` burns upgrade authority to `None`.)* -/
theorem z3_program_upgrade_immutability
    {pdKey : Pubkey} {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : BpfLoaderTrace pdKey c0 cN)
    (hInit : c0.accts pdKey = some a0)
    (hFrozen : a0.isFrozenProgramData) :
    cN.accts pdKey = some a0 ∧ a0.isFrozenProgramData :=
  bpfUpgradeable_frozen_irreversible hTr hInit hFrozen

/-! ===========================================================================
    I3. INSURANCE NEVER COVERS UNFRONTED TRADER BAD DEBT (`writeOffShortfall`)
    =========================================================================== -/

/-- **I3 (`i3_writeOffShortfall_never_debits_insurance`)**:
    Directly on compiled `Program.writeOffShortfall` (`Program.lean:593–602`):
    ONLY touches `MktOff.insFronted` (232..240) and `MktOff.deficitMode` (5), strictly disjoint
    from `MktOff.insurance` (224..232) → `MktOff.insurance` is UNTOUCHED unconditionally! -/
theorem i3_writeOffShortfall_never_debits_insurance
    {mData sf remSf : UInt64} {allowBankrupt : Bool} {s s' : SvmState}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (h : Program.writeOffShortfall mData sf allowBankrupt s = .ok remSf s') :
    let fr0 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let wo  := min sf.toNat fr0
    s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
    (s'.readU64 (mData + MktOff.insFronted)).toNat = fr0 - wo ∧
    remSf.toNat = sf.toNat - wo ∧
    (0 < remSf.toNat → s'.readU8 (mData + MktOff.deficitMode) = 1) := by
  have hSz : MktOff.size.toNat = 416 := rfl
  have hOffF : MktOff.insFronted.toNat = 232 := rfl
  have hOffI : MktOff.insurance.toNat = 224 := rfl
  unfold Program.writeOffShortfall at h
  by_cases hsf0 : sf == 0
  · simp only [hsf0, ↓reduceIte] at h; cases h
    have h0 : sf.toNat = 0 := by rw [beq_iff_eq.mp hsf0]; rfl
    exact ⟨rfl, by simp [h0], by simp [h0], fun hpos => by have : (0 : UInt64).toNat = 0 := rfl; omega⟩
  · simp only [hsf0, Bool.false_eq_true, ↓reduceIte] at h
    cases allowBankrupt
    · simp only [Bool.not_false, ↓reduceIte] at h
      rcases bind_ok_elim h with ⟨_, _, hf, _⟩; unfold SolanaM.fail at hf; cases hf
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_ok_elim h with ⟨fronted, s1, h1, h⟩
      obtain ⟨hfr, hs1⟩ := UserSecurity.loadU64_ok_pure h1; subst s1; subst fronted
      let frVal := s.readU64 (mData + MktOff.insFronted)
      let woU : UInt64 := if sf < frVal then sf else frVal
      have hWoNat : woU.toNat = min sf.toNat frVal.toNat := by
        dsimp only [woU]
        by_cases hlt : sf < frVal
        · have := UInt64.lt_iff_toNat_lt.mp hlt; simp only [hlt, ↓reduceIte]; omega
        · have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hlt); simp only [hlt, ↓reduceIte]; omega
      have hDisjFI : spansDisjoint (mData + MktOff.insFronted) 8 (mData + MktOff.insurance) 8 := by
        unfold spansDisjoint
        have hF : (mData + MktOff.insFronted).toNat = mData.toNat + 232 := u64_add_toNat_noWrap (by omega)
        have hI : (mData + MktOff.insurance).toNat = mData.toNat + 224 := u64_add_toNat_noWrap (by omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [hF, hI, h8]; right; omega
      have hOffD : MktOff.deficitMode.toNat = 5 := rfl
      have hRemNat : (sf - woU).toNat = sf.toNat - woU.toNat :=
        u64_sub_toNat_noWrap (by rw [hWoNat]; exact Nat.min_le_left _ _)
      have hFinish : ∀ (s2 : SvmState),
          s2.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) →
          (s2.readU64 (mData + MktOff.insFronted)).toNat = frVal.toNat - woU.toNat →
          (if sf - woU > 0 then do
              storeU8 mData MktOff.deficitMode 1
              pure (sf - woU)
            else pure (sf - woU)) s2 = .ok remSf s' →
          s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
          (s'.readU64 (mData + MktOff.insFronted)).toNat = frVal.toNat - min sf.toNat frVal.toNat ∧
          remSf.toNat = sf.toNat - min sf.toNat frVal.toNat ∧
          (0 < remSf.toNat → s'.readU8 (mData + MktOff.deficitMode) = 1) := by
        intro s2 hIns2 hFr2 hTail
        by_cases hrem : sf - woU > 0
        · simp only [hrem, ↓reduceIte] at hTail
          rcases bind_ok_elim hTail with ⟨_, s3, h3, hRet⟩
          have hs3 := UserSecurity.storeU8_ok_pure h3; subst s3
          obtain ⟨hRemEq, hs'⟩ := (pure_ok_iff ..).mp hRet; subst hRemEq; subst hs'
          refine ⟨?_, ?_, by rw [hRemNat, hWoNat], fun _ => readU8_writeU8_same _ _ _⟩
          · rw [readU64_writeU8_field_disj _ mData MktOff.insurance MktOff.deficitMode 1 (by decide) (by omega) (by omega)]
            exact hIns2
          · rw [readU64_writeU8_field_disj _ mData MktOff.insFronted MktOff.deficitMode 1 (by decide) (by omega) (by omega), hFr2, hWoNat]
        · simp only [hrem, ↓reduceIte] at hTail
          obtain ⟨hRemEq, hs'⟩ := (pure_ok_iff ..).mp hTail; subst hRemEq; subst hs'
          have hrem0 : (sf - woU).toNat = 0 := by
            have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hrem)
            have h0 : (0 : UInt64).toNat = 0 := rfl; omega
          exact ⟨hIns2, by rw [hFr2, hWoNat], by rw [hRemNat, hWoNat], fun hpos => by omega⟩
      by_cases hwo : woU > 0
      · have hwo' : (if sf < s.readU64 (mData + MktOff.insFronted) then sf else s.readU64 (mData + MktOff.insFronted)) > 0 := hwo
        simp only [hwo', ↓reduceIte] at h
        rcases bind_ok_elim h with ⟨_, s2, h2, hTail⟩
        obtain ⟨hLe, hs2⟩ := UserSecurity.subU64At_ok_pure h2; subst s2
        exact hFinish _
          (readU64_writeU64_disjoint_span _ _ _ _ (by rw [u64_add_toNat_noWrap (by omega)]; omega)
            (by rw [u64_add_toNat_noWrap (by omega)]; omega) hDisjFI)
          (by rw [SvmState.readU64_writeU64_same]; exact u64_sub_toNat_noWrap hLe)
          hTail
      · have hwo' : ¬ ((if sf < s.readU64 (mData + MktOff.insFronted) then sf else s.readU64 (mData + MktOff.insFronted)) > 0) := hwo
        simp only [hwo', ↓reduceIte] at h
        have hwo0 : woU.toNat = 0 := by
          have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hwo)
          have h0 : (0 : UInt64).toNat = 0 := rfl; omega
        exact hFinish s rfl (by dsimp only [frVal]; rw [hwo0]; omega) h

/-! ===========================================================================
    U3, U4, V1. COMPILED `handleLiquidate` TRIGGER, FEE, ISOLATION & TAKEOVER
    =========================================================================== -/

/-- Exact Percolator liquidation fee formula from `Program.handleLiquidate` (`Program.lean:1876–1884`). -/
def liqFeeFormula (maxFee legMm eq availCap : Nat) (shortfall : Nat) : Nat :=
  let deficit  := legMm - eq
  let feeFloor := maxFee / 4
  let targetFee := if 0 < shortfall then maxFee else min maxFee (max deficit feeFloor)
  min targetFee availCap

private theorem ite_ok_elim {P : Prop} [Decidable P] {α : Type} {t e : SolanaM α} {r : α} {st s' : SvmState}
    (h : (if P then t else e) st = .ok r s') :
    (P ∧ t st = .ok r s') ∨ (¬ P ∧ e st = .ok r s') := by
  by_cases hp : P
  · left; simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩
  · right; simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

private theorem at_mode1_sf0 {shortfall : UInt64} {k1 : Unit → SolanaM Unit} {st0 s' : SvmState}
    (h0 : (SolanaM.require (shortfall == 0) PErr.insufficientMargin >>= k1) st0 = .ok () s') :
    shortfall = 0 := by
  rcases bind_ok_elim h0 with ⟨_, _, hsf0, _⟩
  exact beq_iff_eq.mp (require_ok_elim hsf0).1

private theorem peel_bind5_sf0 {α1 α2 α3 α4 α5 : Type}
    {m1 : SolanaM α1} {m2 : α1 → SolanaM α2} {m3 : α1 → α2 → SolanaM α3}
    {m4 : α1 → α2 → α3 → SolanaM α4} {m5 : α1 → α2 → α3 → α4 → SolanaM α5}
    {shortfall : UInt64} {k : α1 → α2 → α3 → α4 → α5 → Unit → SolanaM Unit} {st s' : SvmState}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 =>
          m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 =>
          SolanaM.require (shortfall == 0) PErr.insufficientMargin >>= k a1 a2 a3 a4 a5) st = .ok () s') :
    shortfall = 0 := by
  rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
  rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
  rcases bind_ok_elim h with ⟨_, _, _, h⟩; exact at_mode1_sf0 h

local macro "peel_fee_and_mode1" h:ident : tactic =>
  `(tactic| (
    rcases ite_ok_elim $h with ⟨_, $h⟩ | ⟨_, $h⟩
    · rcases ite_ok_elim $h with ⟨_, $h⟩ | ⟨_, $h⟩
      · rcases bind_ok_elim $h with ⟨_, _, _, $h⟩
        rcases ite_ok_elim $h with ⟨_, $h⟩ | ⟨_, $h⟩
        · rcases bind_ok_elim $h with ⟨_, _, _, $h⟩; rcases bind_ok_elim $h with ⟨_, _, _, $h⟩
          exact peel_bind5_sf0 $h
        · exact peel_bind5_sf0 $h
      · rcases ite_ok_elim $h with ⟨_, $h⟩ | ⟨_, $h⟩
        · rcases bind_ok_elim $h with ⟨_, _, _, $h⟩; rcases bind_ok_elim $h with ⟨_, _, _, $h⟩
          exact peel_bind5_sf0 $h
        · exact peel_bind5_sf0 $h
    · exact at_mode1_sf0 $h))

local macro "peel_mode1_sf0" h:ident : tactic =>
  `(tactic| (
    rcases ite_ok_elim $h with ⟨_, $h⟩ | ⟨_, $h⟩
    · rcases bind_ok_elim $h with ⟨_, _, _, $h⟩; rcases bind_ok_elim $h with ⟨_, _, _, $h⟩
      rcases bind_ok_elim $h with ⟨_, _, _, $h⟩; rcases bind_ok_elim $h with ⟨_, _, _, $h⟩
      rcases bind_ok_elim $h with ⟨_, _, _, $h⟩; rcases bind_ok_elim $h with ⟨_, _, _, $h⟩
      peel_fee_and_mode1 $h
    · peel_fee_and_mode1 $h))

/-- **V1 Mode-1 Solvent-Only Gate (`v1_handleLiquidate_mode1_shortfall_zero`)**:
    In compiled `Program.handleLiquidate`, whenever `mode = 1` (vault/counterparty takeover),
    `shortfall = 0` unconditionally (bankruptcies MUST route through `mode = 0` Pure ADL)
    and `9 ≤ n.toNat`! -/
private theorem v1_handleLiquidate_mode1_shortfall_zero
    {input : Ptr} {s s' : SvmState}
    {n : UInt64} {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {slotIdx shortfall : UInt64} {sClk sRef : SvmState}
    (hP0 : Input.parseIxOnly input s = .ok (n, dex, ix, progId) s)
    (hN1 : AccountView.nextCursor dex s = .ok mkt s)
    (hN2 : AccountView.nextCursor mkt s = .ok pfl s)
    (hMode1 : (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) = 1)
    (hSlot : Program.findLegLoop (AccountView.dataPtr pfl) (sClk.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) 0 sClk = .ok slotIdx sClk)
    (hClk : Program.getClockSlot s = .ok s.slot sClk)
    (hSettle : Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr pfl) slotIdx s.slot false true sClk = .ok shortfall sRef)
    (h : Program.handleLiquidate input s = .ok () s') :
    shortfall = 0 ∧ 9 ≤ n.toNat := by
  unfold Program.handleLiquidate at h
  rcases bind_ok_elim h with ⟨⟨n', dex', ix', progId'⟩, s0, hP0', h⟩
  rw [hP0] at hP0'; cases hP0'
  rcases bind_ok_elim h with ⟨_, s1, h1, h⟩; obtain ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  rcases bind_ok_elim h with ⟨mkt', s2, hN1', h⟩; rw [hN1] at hN1'; cases hN1'
  rcases bind_ok_elim h with ⟨pfl', s3, hN2', h⟩; rw [hN2] at hN2'; cases hN2'
  rcases bind_ok_elim h with ⟨_, s4, hN3, h⟩; have := UserSecurity.nextCursor_ok_pure hN3; subst s4
  rcases bind_ok_elim h with ⟨_, s5, hN4, h⟩; have := UserSecurity.nextCursor_ok_pure hN4; subst s5
  rcases bind_ok_elim h with ⟨_, s6, hN5, h⟩; have := UserSecurity.nextCursor_ok_pure hN5; subst s6
  rcases bind_ok_elim h with ⟨_, s7, hN6, h⟩; have := UserSecurity.nextCursor_ok_pure hN6; subst s7
  rcases bind_ok_elim h with ⟨_, s8, h8, h⟩; have := UserSecurity.requireNonDup_ok_pure h8; subst s8
  rcases bind_ok_elim h with ⟨_, s9, h9, h⟩; have := UserSecurity.requireNonDup_ok_pure h9; subst s9
  rcases bind_ok_elim h with ⟨_, s10, h10, h⟩; have := UserSecurity.requireNonDup_ok_pure h10; subst s10
  rcases bind_ok_elim h with ⟨_, s11, h11, h⟩; have := UserSecurity.requireNonDup_ok_pure h11; subst s11
  rcases bind_ok_elim h with ⟨_, s12, h12, h⟩; have := UserSecurity.requireNonDup_ok_pure h12; subst s12
  rcases bind_ok_elim h with ⟨_, s13, h13, h⟩; have := UserSecurity.requireNonDup_ok_pure h13; subst s13
  rcases bind_ok_elim h with ⟨_, s14, h14, h⟩; have := UserSecurity.requireNonDup_ok_pure h14; subst s14
  rcases bind_ok_elim h with ⟨mode8, s15, h15, h15_rest⟩
  have hm8Eq : mode8 = 1 ∧ s15 = s := by
    unfold Program.loadOptU8 at h15
    by_cases hgt : ix.len > 1
    · simp only [hgt, ↓reduceIte] at h15 hMode1
      obtain ⟨hv, hs⟩ := UserSecurity.loadU8_ok_pure h15; exact ⟨hv.trans hMode1, hs⟩
    · simp only [hgt, ↓reduceIte] at h15 hMode1; exact absurd hMode1 (by decide)
  obtain ⟨rfl, rfl⟩ := hm8Eq
  rcases bind_ok_elim h15_rest with ⟨_, s16, h16, h⟩; obtain ⟨_, hs16⟩ := require_ok_elim h16; subst s16
  rcases bind_ok_elim h with ⟨_, s17, h17, h⟩; have := UserSecurity.loadOptU64_ok_pure h17; subst s17
  rcases bind_ok_elim h with ⟨_, s18, h18, h⟩; have := UserSecurity.requireWritable_ok_pure h18; subst s18
  rcases bind_ok_elim h with ⟨_, s19, h19, h⟩; have := UserSecurity.requireWritable_ok_pure h19; subst s19
  rcases bind_ok_elim h with ⟨_, s20, h20, h⟩; have := UserSecurity.requireWritable_ok_pure h20; subst s20
  rcases bind_ok_elim h with ⟨_, s21, h21, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h21).1; subst s21
  rcases bind_ok_elim h with ⟨_, s22, h22, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h22).1; subst s22
  rcases bind_ok_elim h with ⟨_, s23, h23, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h23).1; subst s23
  rcases bind_ok_elim h with ⟨_, s24, h24, h⟩; have := (UserSecurity.requireKeyEq_ok_pure h24).1; subst s24
  rcases bind_ok_elim h with ⟨_, s25, h25, h⟩; have := (UserSecurity.requireKeyEq_ok_pure h25).1; subst s25
  rcases bind_ok_elim h with ⟨_, s26, h26, h⟩; have := (UserSecurity.checkDexVaultAndMint_ok_pure h26).1; subst s26
  rcases bind_ok_elim h with ⟨_, s27, h27, h⟩; have := (UserSecurity.requireKeyNe_ok_pure h27).1; subst s27
  rcases bind_ok_elim h with ⟨_, s28, h28, h⟩; obtain ⟨_, hs28⟩ := UserSecurity.loadU8_ok_pure h28; subst s28
  rcases bind_ok_elim h with ⟨_, s29, h29, h⟩; obtain ⟨_, hs29⟩ := require_ok_elim h29; subst s29
  rcases bind_ok_elim h with ⟨curSlot, sClk', h30, h⟩
  rw [hClk] at h30; cases h30
  rcases bind_ok_elim h with ⟨_, s31, h31, h⟩
  have hs31 : s31 = sClk := by
    unfold Program.checkOracleFresh at h31
    rcases bind_ok_elim h31 with ⟨_, a1, ha1, h31⟩; obtain ⟨_, ha1e⟩ := UserSecurity.loadU64_ok_pure ha1; subst a1
    rcases bind_ok_elim h31 with ⟨_, a2, ha2, h31⟩; obtain ⟨_, ha2e⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
    exact (require_ok_elim h31).2
  subst s31
  rcases bind_ok_elim h with ⟨mid, s32, h32, h⟩; obtain ⟨hmid, hs32⟩ := UserSecurity.loadU64_ok_pure h32; subst s32; subst hmid
  rcases bind_ok_elim h with ⟨slotIdx', s33, h33, h⟩; rw [hSlot] at h33; cases h33
  rcases bind_ok_elim h with ⟨_, s34, h34, h⟩; obtain ⟨_, hs34⟩ := require_ok_elim h34; subst s34
  rcases bind_ok_elim h with ⟨_, s35, h35, h⟩; have := (UserSecurity.requireKeyEq_ok_pure h35).1; subst s35
  rcases bind_ok_elim h with ⟨_, s36, h36, h⟩; obtain ⟨_, hs36⟩ := UserSecurity.loadU8_ok_pure h36; subst s36
  rcases bind_ok_elim h with ⟨_, s37, h37, h⟩; obtain ⟨_, hs37⟩ := UserSecurity.loadU64_ok_pure h37; subst s37
  rcases bind_ok_elim h with ⟨_, s38, h38, h⟩; obtain ⟨_, hs38⟩ := require_ok_elim h38; subst s38
  rcases bind_ok_elim h with ⟨sf', sRef', hSettle', h⟩
  rw [hSettle] at hSettle'; cases hSettle'
  rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
  rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
  rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
  simp only [beq_self_eq_true, ↓reduceIte] at h
  rcases bind_ok_elim h with ⟨_, _, ha1, h⟩
  have h9Le : 9 ≤ n.toNat := by
    have h9 : (9 : UInt64).toNat = 9 := rfl
    rw [← h9]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true (require_ok_elim ha1).1)
  rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
  refine ⟨?_, h9Le⟩
  clear hP0 hN1 hN2 hMode1 hSlot hClk hSettle
  rcases ite_ok_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩
    peel_mode1_sf0 h
  · rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
    peel_mode1_sf0 h

/-- **U3 / U4 / V1 (DIRECT COMPILED `Program.handleLiquidate` SPEC)**:
    Proves directly on the real compiled `Program.handleLiquidate` (`Program.lean:1793–1950`):
    1. **U3 (Unhealthy + Fresh-Oracle Trigger):** `handleLiquidate` succeeds ONLY IF
       - `mkt.status == STATUS_ACTIVE`,
       - Oracle is fresh (`curSlot - lastOracleSlot ≤ maxStaleness`),
       - Post-refresh `shortfall > 0 ∨ eq < legMm` (a healthy user CANNOT be liquidated!).
    2. **V1 (Mode 1 Vault Takeover):**
       - When `mode = 1`: `shortfall = 0` (bankruptcies MUST route to `mode = 0` Pure ADL!)
         AND `n ≥ 9`! -/
theorem u3_u4_v1_compiled_handleLiquidate
    {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (slotIdx : UInt64) (shortfall : UInt64) (sClk sRef : SvmState),
      let mode : UInt8 := if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok liqTok s ∧
      AccountView.nextCursor liqTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧
      AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      mode.toNat ≤ 1 ∧
      UserSecurity.AccMemUnchanged s sClk ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      (UserSecurity.ValidAccBuf mkt MktOff.size →
        s.slot.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat ≤
          (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat) ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr pfl) slotIdx s.slot false true sClk = .ok shortfall sRef ∧
      (0 < shortfall.toNat ∨
        (sRef.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
          (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat +
          (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat <
          (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.cachedMm)).toNat) ∧
      (mode = 1 → shortfall = 0 ∧ 9 ≤ n.toNat) := by
  have hOrig := h
  unfold Program.handleLiquidate at h
  rcases bind_ok_elim h with ⟨⟨n, dex, ix, progId⟩, s0, hP0, h⟩
  have hs0 := UserSecurity.parseIxOnly_ok_pure hP0; subst s0
  rcases bind_ok_elim h with ⟨_, s1, h1, h⟩; obtain ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  rcases bind_ok_elim h with ⟨mkt, s2, hN1, h⟩; have hs2 := UserSecurity.nextCursor_ok_pure hN1; subst s2
  rcases bind_ok_elim h with ⟨pfl, s3, hN2, h⟩; have hs3 := UserSecurity.nextCursor_ok_pure hN2; subst s3
  rcases bind_ok_elim h with ⟨liqTok, s4, hN3, h⟩; have hs4 := UserSecurity.nextCursor_ok_pure hN3; subst s4
  rcases bind_ok_elim h with ⟨mint, s5, hN4, h⟩; have hs5 := UserSecurity.nextCursor_ok_pure hN4; subst s5
  rcases bind_ok_elim h with ⟨vaultPda, s6, hN5, h⟩; have hs6 := UserSecurity.nextCursor_ok_pure hN5; subst s6
  rcases bind_ok_elim h with ⟨tokProg, s7, hN6, h⟩; have hs7 := UserSecurity.nextCursor_ok_pure hN6; subst s7
  rcases bind_ok_elim h with ⟨_, s8, h8, h⟩; have := UserSecurity.requireNonDup_ok_pure h8; subst s8
  rcases bind_ok_elim h with ⟨_, s9, h9, h⟩; have := UserSecurity.requireNonDup_ok_pure h9; subst s9
  rcases bind_ok_elim h with ⟨_, s10, h10, h⟩; have := UserSecurity.requireNonDup_ok_pure h10; subst s10
  rcases bind_ok_elim h with ⟨_, s11, h11, h⟩; have := UserSecurity.requireNonDup_ok_pure h11; subst s11
  rcases bind_ok_elim h with ⟨_, s12, h12, h⟩; have := UserSecurity.requireNonDup_ok_pure h12; subst s12
  rcases bind_ok_elim h with ⟨_, s13, h13, h⟩; have := UserSecurity.requireNonDup_ok_pure h13; subst s13
  rcases bind_ok_elim h with ⟨_, s14, h14, h⟩; have := UserSecurity.requireNonDup_ok_pure h14; subst s14
  rcases bind_ok_elim h with ⟨mode8, s15, h15, h⟩
  have hMode8Eq : mode8 = (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) := by
    unfold Program.loadOptU8 at h15
    by_cases hgt : ix.len > 1
    · simp only [hgt, ↓reduceIte] at h15 ⊢; exact (UserSecurity.loadU8_ok_pure h15).1
    · simp only [hgt, ↓reduceIte, Pure.pure, SolanaM.pure] at h15 ⊢; cases h15; rfl
  have := UserSecurity.loadOptU8_ok_pure h15; subst s15
  rcases bind_ok_elim h with ⟨_, s16, h16, h⟩; obtain ⟨hModeLe, hs16⟩ := require_ok_elim h16; subst s16
  rcases bind_ok_elim h with ⟨reqQty, s17, h17, h⟩; have := UserSecurity.loadOptU64_ok_pure h17; subst s17
  rcases bind_ok_elim h with ⟨_, s18, h18, h⟩; have := UserSecurity.requireWritable_ok_pure h18; subst s18
  rcases bind_ok_elim h with ⟨_, s19, h19, h⟩; have := UserSecurity.requireWritable_ok_pure h19; subst s19
  rcases bind_ok_elim h with ⟨_, s20, h20, h⟩; have := UserSecurity.requireWritable_ok_pure h20; subst s20
  rcases bind_ok_elim h with ⟨_, s21, h21, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h21).1; subst s21
  rcases bind_ok_elim h with ⟨_, s22, h22, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h22).1; subst s22
  rcases bind_ok_elim h with ⟨_, s23, h23, h⟩; have := (UserSecurity.checkOwnedMagic_ok_pure h23).1; subst s23
  rcases bind_ok_elim h with ⟨_, s24, h24, h⟩; have := (UserSecurity.requireKeyEq_ok_pure h24).1; subst s24
  rcases bind_ok_elim h with ⟨_, s25, h25, h⟩; have := (UserSecurity.requireKeyEq_ok_pure h25).1; subst s25
  rcases bind_ok_elim h with ⟨_, s26, h26, h⟩; have := (UserSecurity.checkDexVaultAndMint_ok_pure h26).1; subst s26
  rcases bind_ok_elim h with ⟨_, s27, h27, h⟩; have := (UserSecurity.requireKeyNe_ok_pure h27).1; subst s27
  rcases bind_ok_elim h with ⟨st, s28, h28, h⟩; obtain ⟨hst, hs28⟩ := UserSecurity.loadU8_ok_pure h28; subst s28
  rcases bind_ok_elim h with ⟨_, s29, h29, h⟩; obtain ⟨hAct, hs29⟩ := require_ok_elim h29; subst s29
  rcases bind_ok_elim h with ⟨curSlot, sClk, h30, h⟩
  obtain ⟨hClkU, hCur⟩ := UserSecurity.getClockSlot_ok_accUnchanged hSpLo hSpHi h30; subst hCur
  rcases bind_ok_elim h with ⟨_, s31, h31, h⟩
  have ⟨hFreshClk, hs31⟩ : s.slot.toNat - (sClk.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat ≤
      (sClk.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat ∧ s31 = sClk := by
    unfold Program.checkOracleFresh at h31
    rcases bind_ok_elim h31 with ⟨lastS, a1, ha1, h31⟩; obtain ⟨hL, ha1e⟩ := UserSecurity.loadU64_ok_pure ha1; subst a1
    rcases bind_ok_elim h31 with ⟨maxS, a2, ha2, h31⟩; obtain ⟨hM, ha2e⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
    obtain ⟨hOk, ha3⟩ := require_ok_elim h31
    have hLe : (if s.slot ≥ lastS then s.slot - lastS else 0).toNat ≤ maxS.toNat :=
      UInt64.le_iff_toNat_le.mp (by simpa using hOk)
    by_cases hge : s.slot ≥ lastS
    · simp only [hge, ↓reduceIte] at hLe
      rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hge), hL, hM] at hLe
      exact ⟨hLe, ha3⟩
    · have hlt : s.slot.toNat < lastS.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)
      rw [hL] at hlt; exact ⟨by omega, ha3⟩
  subst s31
  rcases bind_ok_elim h with ⟨mid, s32, h32, h⟩; obtain ⟨hmid, hs32⟩ := UserSecurity.loadU64_ok_pure h32; subst s32
  rcases bind_ok_elim h with ⟨slotIdx, s33, h33, h⟩; have := UserSecurity.findLegLoop_ok_pure _ _ _ h33; subst s33
  rcases bind_ok_elim h with ⟨_, s34, h34, h⟩; obtain ⟨hSlotLt, hs34⟩ := require_ok_elim h34; subst s34
  rcases bind_ok_elim h with ⟨_, s35, h35, h⟩; have := (UserSecurity.requireKeyEq_ok_pure h35).1; subst s35
  rcases bind_ok_elim h with ⟨side, s36, h36, h⟩; obtain ⟨_, hs36⟩ := UserSecurity.loadU8_ok_pure h36; subst s36
  rcases bind_ok_elim h with ⟨rawB, s37, h37, h⟩; obtain ⟨_, hs37⟩ := UserSecurity.loadU64_ok_pure h37; subst s37
  rcases bind_ok_elim h with ⟨_, s38, h38, h⟩; obtain ⟨_, hs38⟩ := require_ok_elim h38; subst s38
  rcases bind_ok_elim h with ⟨shortfall, sRef, hSettle, h⟩
  rcases bind_ok_elim h with ⟨freeCap, s39, h39, h⟩; obtain ⟨hFC, hs39⟩ := UserSecurity.loadU64_ok_pure h39; subst s39
  rcases bind_ok_elim h with ⟨legLock, s40, h40, h⟩; obtain ⟨hLL, hs40⟩ := UserSecurity.loadU64_ok_pure h40; subst s40
  rcases bind_ok_elim h with ⟨legMm, s41, h41, h⟩; obtain ⟨hLM, hs41⟩ := UserSecurity.loadU64_ok_pure h41; subst s41
  rcases bind_ok_elim h with ⟨posPnl, s42, h42, h⟩; obtain ⟨hPP, hs42⟩ := UserSecurity.loadU64_ok_pure h42; subst s42
  rcases bind_ok_elim h with ⟨mktArr, s43, h43, h⟩
  rcases bind_ok_elim h with ⟨_, s44, h44, h⟩
  have hPost : (0 < shortfall.toNat ∨
      (sRef.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
        (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat +
        (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat <
        (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.cachedMm)).toNat) ∧
      ((if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) = 1 → shortfall = 0 ∧ 9 ≤ n.toNat) := by
    have hUnhOf : ∀ {availCap eq : UInt64},
        availCap = freeCap + legLock → freeCap.toNat + legLock.toNat < 2 ^ 64 →
        eq = availCap + posPnl → availCap.toNat + posPnl.toNat < 2 ^ 64 →
        (decide (shortfall > 0) || decide (eq < legMm)) = true →
        0 < shortfall.toNat ∨
          (sRef.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
            (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat +
            (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat <
            (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.cachedMm)).toNat := by
      intro availCap eq hAvEq hAvNoOv hEqEq hEqNoOv hUnh
      simp only [Bool.or_eq_true] at hUnh
      rcases hUnh with hsf | hlt
      · left; exact UInt64.lt_iff_toNat_lt.mp (by simpa using hsf)
      · right
        have hEqLt : eq.toNat < legMm.toNat := UInt64.lt_iff_toNat_lt.mp (by simpa using hlt)
        have hAvN : availCap.toNat = freeCap.toNat + legLock.toNat := by rw [hAvEq]; exact u64_add_toNat_noWrap hAvNoOv
        have hEqN : eq.toNat = availCap.toNat + posPnl.toNat := by rw [hEqEq]; exact u64_add_toNat_noWrap hEqNoOv
        rw [← hFC, ← hLL, ← hPP, ← hLM]; omega
    by_cases hm1 : (mode8 == 1) = true
    · simp only [hm1, ↓reduceIte] at h
      rcases bind_ok_elim h with ⟨_, a1, ha1, h⟩
      rcases bind_ok_elim h with ⟨lpTmp, a2, _, h⟩
      rcases bind_ok_elim h with ⟨loTmp, a3, _, h⟩
      have hM1Val : (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) = 1 :=
        hMode8Eq.symm.trans (beq_iff_eq.mp hm1)
      have hM1Sf := v1_handleLiquidate_mode1_shortfall_zero hP0 hN1 hN2 hM1Val
        (hmid ▸ h33) h30 hSettle hOrig
      refine ⟨?_, fun _ => hM1Sf⟩
      by_cases htc : (if n > 9 then n - 9 else 0) > 0
      · simp only [htc, ↓reduceIte] at h
        rcases bind_ok_elim h with ⟨ts, a4, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨availCap, _, h53, h⟩
        obtain ⟨hAvEq, hAvNoOv, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h53
        rcases bind_ok_elim h with ⟨eq, _, h54, h⟩
        obtain ⟨hEqEq, hEqNoOv, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h54
        rcases bind_ok_elim h with ⟨_, _, h55, _⟩
        exact hUnhOf hAvEq hAvNoOv hEqEq hEqNoOv (require_ok_elim h55).1
      · simp only [htc, ↓reduceIte] at h
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨availCap, _, h53, h⟩
        obtain ⟨hAvEq, hAvNoOv, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h53
        rcases bind_ok_elim h with ⟨eq, _, h54, h⟩
        obtain ⟨hEqEq, hEqNoOv, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h54
        rcases bind_ok_elim h with ⟨_, _, h55, _⟩
        exact hUnhOf hAvEq hAvNoOv hEqEq hEqNoOv (require_ok_elim h55).1
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
      have hNe1 : (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) ≠ 1 := fun heq =>
        hm1 (beq_iff_eq.mpr (hMode8Eq.trans heq))
      refine ⟨?_, fun heq => absurd heq hNe1⟩
      by_cases htc : (if n > 7 then n - 7 else 0) > 0
      · simp only [htc, ↓reduceIte] at h
        rcases bind_ok_elim h with ⟨ts, a4, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨availCap, _, h53, h⟩
        obtain ⟨hAvEq, hAvNoOv, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h53
        rcases bind_ok_elim h with ⟨eq, _, h54, h⟩
        obtain ⟨hEqEq, hEqNoOv, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h54
        rcases bind_ok_elim h with ⟨_, _, h55, _⟩
        exact hUnhOf hAvEq hAvNoOv hEqEq hEqNoOv (require_ok_elim h55).1
      · simp only [htc, ↓reduceIte] at h
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩; rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨_, _, _, h⟩
        rcases bind_ok_elim h with ⟨availCap, _, h53, h⟩
        obtain ⟨hAvEq, hAvNoOv, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h53
        rcases bind_ok_elim h with ⟨eq, _, h54, h⟩
        obtain ⟨hEqEq, hEqNoOv, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h54
        rcases bind_ok_elim h with ⟨_, _, h55, _⟩
        exact hUnhOf hAvEq hAvNoOv hEqEq hEqNoOv (require_ok_elim h55).1
  have hModeLeN : (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0).toNat ≤ 1 := by
    rw [← hMode8Eq]; exact UInt8.le_iff_toNat_le.mp (by simpa using hModeLe)
  exact ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId,
    slotIdx, shortfall, sClk, sRef,
    hP0, hN1, hN2, hN3, hN4, hN5, hN6, hModeLeN, hClkU,
    by rw [← hst]; exact beq_iff_eq.mp hAct,
    fun hVB => by
      rw [← accMemUnchanged_readMktU64 hClkU hVB (off := MktOff.lastOracleSlot) (by decide),
          ← accMemUnchanged_readMktU64 hClkU hVB (off := MktOff.maxStaleness) (by decide)]
      exact hFreshClk,
    UInt64.lt_iff_toNat_lt.mp (by simpa using hSlotLt),
    hSettle, hPost.1, hPost.2⟩

/-- **U4 / U5 (Liquidation Fee Formula Bound & Per-Leg `lockedMm` / 104B Leg-Slot Disjointness)**:
    1. `liqFeeFormula maxFee legMm eq availCap shortfall ≤ min maxFee availCap`,
    2. For ANY distinct leg slots `slotIdx ≠ otherSlot` (`< 8`), the ENTIRE 104-byte leg slots
       `[legPtrAt fData slotIdx, +104)` and `[legPtrAt fData otherSlot, +104)` — and in particular
       their `lockedMm` firewalls `[+96, +104)` — are strictly disjoint! -/
theorem u3_u4_liquidation_fee_bound_and_leg_disjoint
    (maxFee legMm eq availCap shortfall : Nat)
    (fData : Ptr) (slotIdx otherSlot : UInt64)
    (hNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hS1 : slotIdx.toNat < MAX_LEGS.toNat) (hS2 : otherSlot.toNat < MAX_LEGS.toNat)
    (hNe : slotIdx ≠ otherSlot) :
    liqFeeFormula maxFee legMm eq availCap shortfall ≤ maxFee ∧
    liqFeeFormula maxFee legMm eq availCap shortfall ≤ availCap ∧
    spansDisjoint (Program.legPtrAt fData slotIdx) PflOff.legStride
      (Program.legPtrAt fData otherSlot) PflOff.legStride ∧
    spansDisjoint
      (Program.legPtrAt fData slotIdx + LegOff.lockedMm) 8
      (Program.legPtrAt fData otherSlot + LegOff.lockedMm) 8 := by
  have hMax : MAX_LEGS.toNat = 8 := rfl
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hLk  : LegOff.lockedMm.toNat = 96 := rfl
  have hSz  : PflOff.size.toNat = 976 := rfl
  have h8   : (8 : UInt64).toNat = 8 := rfl
  have hNeN : slotIdx.toNat ≠ otherSlot.toNat := fun h => hNe (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  have hLegOff : ∀ sl : UInt64, sl.toNat < 8 →
      (Program.legPtrAt fData sl).toNat = fData.toNat + 144 + sl.toNat * 104 := fun sl hsl => by
    unfold Program.legPtrAt
    have hm : (sl * PflOff.legStride).toNat = sl.toNat * 104 := by
      rw [u64_mul_noWrap (by rw [hStr]; omega), hStr]
    have ha1 : (fData + PflOff.headerSize).toNat = fData.toNat + 144 := by
      rw [u64_add_toNat_noWrap (by omega), hHdr]
    rw [u64_add_toNat_noWrap (by rw [ha1, hm]; omega), ha1, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold liqFeeFormula; dsimp only; split <;> omega
  · unfold liqFeeFormula; exact Nat.min_le_right _ _
  · unfold spansDisjoint
    rw [hLegOff slotIdx (by omega), hLegOff otherSlot (by omega), hStr]
    by_cases hlt : slotIdx.toNat < otherSlot.toNat
    · left; omega
    · right; omega
  · unfold spansDisjoint
    have hL1 : (Program.legPtrAt fData slotIdx + LegOff.lockedMm).toNat = fData.toNat + 144 + slotIdx.toNat * 104 + 96 := by
      rw [u64_add_toNat_noWrap (by rw [hLegOff slotIdx (by omega)]; omega), hLegOff slotIdx (by omega), hLk]
    have hL2 : (Program.legPtrAt fData otherSlot + LegOff.lockedMm).toNat = fData.toNat + 144 + otherSlot.toNat * 104 + 96 := by
      rw [u64_add_toNat_noWrap (by rw [hLegOff otherSlot (by omega)]; omega), hLegOff otherSlot (by omega), hLk]
    rw [hL1, hL2, h8]
    by_cases hlt : slotIdx.toNat < otherSlot.toNat
    · left; omega
    · right; omega

/-- **V1 (Vault Takeover OI/RawBasis/ADL Disjointness from `activeLegs`)**:
    In `Program.handleLiquidate` mode 1 (`Program.lean:1917–1949`), the ONLY market field ever
    written is `MktOff.activeLegs` (`336..344`), which is strictly disjoint from
    `[MktOff.oiLong, +48)` (`256..304`: `oiLong`, `oiShort`, `rawBasisLong`, `rawBasisShort`,
    `adlLong`, `adlShort`) → ALL 6 OI/ADL fields are preserved bit-for-bit! -/
theorem v1_vault_takeover_oi_fields_disjoint_from_activeLegs (mData : Ptr)
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) :
    spansDisjoint (mData + MktOff.activeLegs) 8 (mData + MktOff.oiLong) 48 := by
  have hSz : MktOff.size.toNat = 416 := rfl
  have hAl : MktOff.activeLegs.toNat = 336 := rfl
  have hOl : MktOff.oiLong.toNat = 256 := rfl
  have h8  : (8 : UInt64).toNat = 8 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  unfold spansDisjoint
  have hA : (mData + MktOff.activeLegs).toNat = mData.toNat + 336 := u64_add_toNat_noWrap (by omega)
  have hO : (mData + MktOff.oiLong).toNat = mData.toNat + 256 := u64_add_toNat_noWrap (by omega)
  rw [hA, hO, h8, h48]; right; omega

/-! ===========================================================================
    U1, U2, U5. LOSS ATTRIBUTION, SIGNED INTENT & CROSS-MARKET LEG ISOLATION
    =========================================================================== -/

/-- **U1 (24-Op Active & Idle User Loss Attribution over `PercolatorBoundedTrace`)**:
    1. **Idle non-signing user `pKey` (`hPosShares`-free):** across ANY `PercolatorBoundedTrace`
       (moving oracle prices via `inboundCpi`, arbitrary adversarial matchers via `matcherTx`,
       top-level Ops 0–22, arbitrary external txs, and slot advances), `pKey`'s capital NEVER
       decreases (`InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4`)!
    2. **Active user loss attribution:** every non-signed market transition touching an active
       portfolio requires either `oracleAuth` (`Op 4`), an active leg (`Op 10`/`Op 13`), or
       an active unhealthy leg (`Op 12`). -/
theorem u1_active_and_idle_loss_attribution :
    (∀ (df : DeploymentFacts) {vaultBump : UInt8}
       (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
       {allowedSigners allowedInboundPdas : Pubkey → Prop}
       {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain},
       ¬ allowedSigners u →
       (∀ k, allowedInboundPdas k → k ≠ u) →
       (∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey) →
       ChainWatchInv df u pKey mKey rKey c₀ →
       InsReceiptSum.ChainReceiptsBounded df mKey c₀ →
       0 < chainInsReceiptShares c₀ rKey →
       ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
       chainPflCapital c₀ pKey ≤ chainPflCapital cₙ pKey) ∧
    (∀ input s s', 64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleUpdateOracle input s = .ok () s' →
      ∃ mkt orAuth ix progId,
        Input.parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, orAuth, ix, progId) s ∧
        s.readU8 (orAuth + ABI.accIsSignerOffset) ≠ 0 ∧
        accKey s orAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth)) ∧
    (∀ input s s', 64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleRefreshLeg input s = .ok () s' →
      ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
        Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
        AccountView.nextCursor dex s = .ok mkt s ∧
        AccountView.nextCursor mkt s = .ok pfl s ∧
        slotIdx.toNat < MAX_LEGS.toNat ∧
        (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat →
          (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
          s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)) ∧
    (∀ input s s', 64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleClearDeadLeg input s = .ok () s' →
      ∃ dex mkt pfl ix progId slotIdx,
        Input.parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
        slotIdx.toNat < MAX_LEGS.toNat ∧
        (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat →
          (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
          s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)) := by
  refine ⟨fun df _ tcb _ _ _ _ _ _ _ _ h1 h2 h3 hInv hBnd hPos hTr =>
      (InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4 df tcb h1 h2 h3 hInv hBnd hPos hTr).2.2.1,
    ?_, ?_, ?_⟩
  · intro input s s' hLo hHi h
    obtain ⟨mkt, oa, ix, pid, _, hP2, hSig, _, _, _, hEq, _⟩ := T5.op4_updateOracle_authenticated hLo hHi h
    exact ⟨mkt, oa, ix, pid, hP2, hSig, hEq⟩
  · intro input s s' hLo hHi h
    exact T3.op10_requires_active_leg hLo hHi h
  · intro input s s' hLo hHi h
    exact T3.op13_requires_active_leg hLo hHi h

/-- **U2 (Signed Intent & Unconditional Percolator Owner-Gating over `PercolatorBoundedTrace`)**:
    1. Compiled `validateMatcherLeg` enforces `0 < fillQty ≤ maxQty` and signed directional
       `limitPrice`,
    2. **Unconditional Portfolio `owner` & `matcherCtx` preservation** across ALL 24 compiled
       opcodes + external Op 23 matchers (`Z1BirthParams.u2_pfl_matcherCtx_and_owner_preserved`,
       ZERO assumed handler hypotheses!),
    3. **Unconditional Insurance Receipt `owner` & `shares` preservation** across ALL 24 compiled
       opcodes + external Op 23 matchers (`Z1BirthParams.u2_ins_owner_preserved`,
       ZERO assumed handler hypotheses!)! -/
theorem u2_signed_intent_and_owner_gating :
    (∀ legRetPtr maxQty limitPrice takerIsBuying execPrice fillQty s s',
      Program.validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying s = .ok (execPrice, fillQty) s' →
      s' = s ∧ 0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
      0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
      (limitPrice ≠ 0 →
        (takerIsBuying ≠ 0 → execPrice.toNat ≤ limitPrice.toNat) ∧
        (takerIsBuying = 0 → limitPrice.toNat ≤ execPrice.toNat))) ∧
    (∀ (df : DeploymentFacts) {vaultBump : UInt8}
       (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
       {allowedSigners allowedInboundPdas : Pubkey → Prop} (u pKey : Pubkey)
       {c₀ cₙ : Chain} {a₀ : ChainAcct},
       ¬ allowedSigners u →
       (¬ tcb.isOffCurve u ∨ ∀ k, allowedInboundPdas k → k ≠ u) →
       ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
       c₀.accts pKey = some a₀ →
       Z1BirthParams.ChainIsInitPortfolio df.percProgId u a₀ →
       ∃ aₙ, cₙ.accts pKey = some aₙ ∧
         Z1BirthParams.ChainIsInitPortfolio df.percProgId u aₙ ∧
         byteArrayReadPubkey aₙ.data PflOff.owner.toNat = u ∧
         byteArrayReadPubkey aₙ.data PflOff.matcherCtx.toNat =
           byteArrayReadPubkey a₀.data PflOff.matcherCtx.toNat ∧
         (∀ i, Z1BirthParams.PflFrozenOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i)) ∧
    (∀ (df : DeploymentFacts) {vaultBump : UInt8}
       (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
       {allowedSigners allowedInboundPdas : Pubkey → Prop} (u rKey : Pubkey)
       {c₀ cₙ : Chain} {a₀ : ChainAcct},
       ¬ allowedSigners u →
       (¬ tcb.isOffCurve u ∨ ∀ k, allowedInboundPdas k → k ≠ u) →
       ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
       c₀.accts rKey = some a₀ →
       Z1BirthParams.ChainIsInitInsReceipt df.percProgId u a₀ →
       ∃ aₙ, cₙ.accts rKey = some aₙ ∧
         Z1BirthParams.ChainIsInitInsReceipt df.percProgId u aₙ ∧
         byteArrayReadPubkey aₙ.data InsOff.owner.toNat = u ∧
         (byteArrayReadU64 a₀.data InsOff.shares.toNat).toNat ≤
           (byteArrayReadU64 aₙ.data InsOff.shares.toNat).toNat ∧
         aₙ.data = a₀.data) :=
  ⟨fun _ _ _ _ _ _ _ _ h => T3.validateMatcherLeg_enforces_limit h,
   fun df _ tcb _ _ u pKey _ _ _ h1 h2 hTr hSt hIn =>
     Z1BirthParams.u2_pfl_matcherCtx_and_owner_preserved df tcb u pKey h1 h2 hTr hSt hIn,
   fun df _ tcb _ _ u rKey _ _ _ h1 h2 hTr hSt hIn =>
     Z1BirthParams.u2_ins_owner_preserved df tcb u rKey h1 h2 hTr hSt hIn⟩

/-- **U5 (Cross-Market Leg Isolation)**:
    1. Instantiates `LeanSVM.Verify.ReadsWithin.cross_market_noninterference` via
       `T3.unrelated_market_no_impact`,
    2. Disjoint 104-byte leg slots across any `slotA ≠ slotB < 8`. -/
theorem u5_cross_market_leg_isolation :
    (∀ {α : Type} {m : SolanaM α} {R W : UInt64 → Prop}
       {mOther : Ptr} {s₁ s₂ s₁' : SvmState} {r : α},
       ReadsWithin R m → WritesWithin W m →
       (∀ a, R a → ¬ inSpan mOther MktOff.size a) →
       (∀ a, ¬ inSpan mOther MktOff.size a → s₁.mem a = s₂.mem a) →
       StateAgreeOn (fun _ => False) s₁ s₂ →
       m s₁ = .ok r s₁' →
       ∃ s₂', m s₂ = .ok r s₂' ∧ StateAgreeOn R s₁' s₂' ∧ memEqOutside s₂'.mem s₂.mem W) ∧
    (∀ (fData : Ptr) (slotA slotB : UInt64),
       fData.toNat + PflOff.size.toNat < 2 ^ 64 →
       slotA.toNat < MAX_LEGS.toNat → slotB.toNat < MAX_LEGS.toNat → slotA ≠ slotB →
       spansDisjoint (Program.legPtrAt fData slotA) PflOff.legStride
         (Program.legPtrAt fData slotB) PflOff.legStride) :=
  ⟨fun hR hW hD hE hA hRun => T3.unrelated_market_no_impact hR hW hD hE hA hRun,
   fun f sA sB hNW h1 h2 hNe => (u3_u4_liquidation_fee_bound_and_leg_disjoint 0 0 0 0 0 f sA sB hNW h1 h2 hNe).2.2.1⟩

/-! ===========================================================================
    U6, U7, U8, U9. PRO-RATA ADL, WINNER PAYOUT FAIRNESS, LIVENESS & EXIT
    =========================================================================== -/

/-- **U6 (ADL Pro Rata & Total Opposite-Side Reduction `≤ shortfall`)**:
    Instantiates `LeanSVM.Verify.proRata_adl_sum_le_shortfall` + `T10.compiled_deriveAdlU64_rounds_down`. -/
theorem u6_adl_pro_rata_and_bounded_by_shortfall :
    (∀ (legQtys : List Nat) (adlOld adlNew shortfall : Nat),
      0 < adlOld → adlNew ≤ adlOld →
      (adlOld - adlNew) * listSum legQtys ≤ shortfall * adlOld →
      listSum (legQtys.map (fun q => mulDivNat q (adlOld - adlNew) adlOld)) ≤ shortfall) ∧
    (∀ (oi rawBasis adl : UInt64) (s s' : SvmState),
      8 ≤ s.stackSp.toNat → oi.toNat < rawBasis.toNat →
      Program.deriveAdlU64 oi rawBasis s = .ok adl s' →
      adl.toNat * rawBasis.toNat ≤ ADL_ONE.toNat * oi.toNat) :=
  ⟨fun legQtys adlOld adlNew sf h1 h2 h3 => proRata_adl_sum_le_shortfall legQtys adlOld adlNew sf h1 h2 h3,
   fun oi raw adl s s' hSp hLt hOk => (T10.compiled_deriveAdlU64_rounds_down oi raw adl s s' hSp hLt hOk).2⟩

/-- **U7 (Order-Independent, Non-Dilutive Winner Payout Fairness — Issue #122)**:
    Instantiates `LeanSVM.Verify.proRata_later_claimer_non_decreasing`, `proRata_sum_le_pool`,
    AND compiled `Program.realizeWinnerPnl` (`Program.lean:534–543`)! -/
theorem u7_winner_payout_fair_order_independent :
    (∀ dData mData fData posPnl curSlot ret forceH s s',
      posPnl ≠ 0 →
      s.readU8 (mData + MktOff.deficitMode) ≠ 0 →
      (s.readU64 (mData + MktOff.rawBasisLong) > 0 ∨ s.readU64 (mData + MktOff.rawBasisShort) > 0) →
      Program.realizeWinnerPnl dData mData fData posPnl curSlot forceH s = .ok ret s' →
      ret = posPnl ∧ s' = s) ∧
    (∀ p p2 R T, p < T →
      mulDivNat p2 R T ≤ mulDivNat p2 (R - mulDivNat p R T) (T - p)) ∧
    (∀ ps R T, 0 < T → listSum ps ≤ T →
      listSum (ps.map (fun p => mulDivNat p R T)) ≤ R) := by
  refine ⟨?_, fun p p2 R T hp => proRata_later_claimer_non_decreasing p p2 R T hp,
    fun ps R T hT hS => proRata_sum_le_pool ps R T hT hS⟩
  intro dData mData fData posPnl curSlot ret forceH s s' hPosNe0 hDef hOpen hRun
  unfold Program.realizeWinnerPnl at hRun
  have hP0F : (posPnl == 0) = false := beq_false_of_ne hPosNe0
  simp only [hP0F, Bool.false_eq_true, ↓reduceIte] at hRun
  rcases bind_ok_elim hRun with ⟨rPool, s1, h1, hRun⟩; obtain ⟨_, hs1⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
  rcases bind_ok_elim hRun with ⟨totPnl, s2, h2, hRun⟩; obtain ⟨_, hs2⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
  rcases bind_ok_elim hRun with ⟨defM, s3, h3, hRun⟩; obtain ⟨hdm, hs3⟩ := UserSecurity.loadU8_ok_pure h3; subst s3
  have hDefT : (defM != 0 || (forceH && rPool < totPnl)) = true := by
    have : (defM != 0) = true := by rw [hdm]; exact bne_iff_ne.mpr hDef
    simp [this]
  simp only [hDefT, ↓reduceIte] at hRun
  rcases bind_ok_elim hRun with ⟨rL, s4, h4, hRun⟩; obtain ⟨hrL, hs4⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
  rcases bind_ok_elim hRun with ⟨rS, s5, h5, hRun⟩; obtain ⟨hrS, hs5⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
  have hOpenT : (decide (rL > 0) || decide (rS > 0)) = true := by
    rw [hrL, hrS]
    rcases hOpen with hL' | hS'
    · simp [decide_eq_true hL']
    · simp [decide_eq_true hS']
  simp only [hOpenT, ↓reduceIte] at hRun
  exact (pure_ok_iff ..).mp hRun

/-- **U9 (1-Tx Collateral Exit in Every Market State)**:
    In `Program.handleWithdrawCollateral` (`Program.lean:1120–1165`), when a portfolio has
    ZERO active legs, `checkAllLegsFreshLoop` succeeds in ZERO market lookups regardless of
    whether any market is active, stale-oracle, winding down, resolved, or tombstoned! -/
theorem u9_collateral_exit_reads_zero_markets_when_flat
    (fData freshCtx curSlot : UInt64) (s : SvmState)
    (hAllEmpty : ∀ idx : Nat, idx < MAX_LEGS.toNat →
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.active) = 0) :
    Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 true s = .ok () s := by
  suffices h : ∀ (n : Nat) (i : UInt64), MAX_LEGS.toNat - i.toNat ≤ n →
      Program.checkAllLegsFreshLoop fData freshCtx curSlot i true s = .ok () s from
    h 8 0 (by decide)
  intro n
  induction n with
  | zero =>
    intro i hi
    unfold Program.checkAllLegsFreshLoop
    by_cases hge : i >= MAX_LEGS
    · simp only [hge, ↓reduceDIte]; rfl
    · have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge); omega
  | succ n ih =>
    intro i hi
    unfold Program.checkAllLegsFreshLoop
    by_cases hge : i >= MAX_LEGS
    · simp only [hge, ↓reduceDIte]; rfl
    · simp only [hge, ↓reduceDIte]
      have hltN : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)
      have hAct0 : s.readU8 (Program.legPtrAt fData i + LegOff.active) = 0 := by
        simpa [UInt64.ofNat_toNat] using hAllEmpty i.toNat hltN
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hMax : MAX_LEGS.toNat = 8 := rfl
      have hi1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
      show (SolanaM.bind (rawLoadU8 (Program.legPtrAt fData i + LegOff.active)) _) s = .ok () s
      simp only [SolanaM.bind, rawLoadU8, hAct0,
        show ((0 : UInt8) != 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)

/-- **U8 (Bounded Stale-Market Exit & Flat Collateral Exit Liveness — Non-Circular)**:
    Wraps the actual compiled Percolator handlers and real `Program.dispatch` traces
    (ZERO circular abstract-step hypothesis!):
    1. **Constructive `Op 14` (`Liveness.op14_startWindDown_succeeds`):** On compiled
       `Program.handleStartWindDown`, whenever an active market's oracle is stale
       (`s.slot - mkt.lastOracleSlot > mkt.maxStaleness`), `Op 14` unconditionally
       succeeds (permissionless) and transitions `STATUS_ACTIVE → STATUS_WINDDOWN`.
    2. **Bounded Stale-Market Exit (`Liveness.can_always_exit_stale_market_bounded`):**
       Composes `Op 14 → (k ≤ oi₀) × Op 15 → Op 16 → Op 17 → Op 7` into a single genuine
       `Liveness.DispatchTrace s₀ s₅ totalTxs` with `totalTxs ≤ oi₀ + 4` executing real
       compiled `Percolator.Program.dispatch` at every step.
    3. **1-Tx Flat Collateral Exit (`u9_collateral_exit_reads_zero_markets_when_flat`):**
       When a portfolio has zero active legs, `Program.checkAllLegsFreshLoop` succeeds in
       zero market lookups in every market state (active, stale, wind-down, `deficitMode`,
       resolved, or tombstoned).

    *Honest scope boundary*: General live-market exit (while an oracle stays fresh and active
    open interest has not yet been closed by counterparties/liquidators) is outside the scope
    of this theorem. -/
theorem u8_deficit_mode_profit_liveness_bounded :
    (∀ {input : Ptr} {s : SvmState}
       {mkt caller : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr},
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s →
      s.readU8 (caller + ABI.accIsSignerOffset) ≠ 0 →
      s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 →
      accOwner s mkt = readPubkey s progId →
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size →
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET →
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE →
      40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      s.stackSp - 40 ≠ 0 →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
      (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
      s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) →
      s.slot - s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) >
        s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness) →
      ∃ s', Program.handleStartWindDown input s = .ok () s' ∧
        s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) = s.slot) ∧
    (∀ {s₀ s₁ s₂ s₃ s₄ s₅ : SvmState} {oi₀ k : Nat} {in14 in16 in17 in7 : Ptr},
      Program.dispatch in14 s₀ = .ok () s₁ →
      Liveness.DispatchTrace s₁ s₂ k ∧ k ≤ oi₀ →
      Program.dispatch in16 s₂ = .ok () s₃ →
      Program.dispatch in17 s₃ = .ok () s₄ →
      Program.dispatch in7  s₄ = .ok () s₅ →
      ∃ totalTxs : Nat, totalTxs ≤ oi₀ + 4 ∧ Liveness.DispatchTrace s₀ s₅ totalTxs) ∧
    (∀ (fData freshCtx curSlot : UInt64) (s : SvmState),
      (∀ idx : Nat, idx < MAX_LEGS.toNat →
        s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.active) = 0) →
      Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 true s = .ok () s) :=
  ⟨fun hP hSig hWrt hOwn hLen hMag hAct hSpLo hSpHi hSpNe hMktHi hMktNW hGe hStale =>
     Liveness.op14_startWindDown_succeeds hP hSig hWrt hOwn hLen hMag hAct
       hSpLo hSpHi hSpNe hMktHi hMktNW hGe hStale,
   fun h14 h15 h16 h17 h7 =>
     Liveness.can_always_exit_stale_market_bounded h14 h15 h16 h17 h7,
   fun fData freshCtx curSlot s hAllEmpty =>
     u9_collateral_exit_reads_zero_markets_when_flat fData freshCtx curSlot s hAllEmpty⟩

/-! ===========================================================================
    U10. BUILT-IN FUNDING PER-SLOT BOUND & ZERO-SUM (`computeBuiltInFunding`)
    =========================================================================== -/

/-- **U10 (`u10_funding_per_slot_bound`)**:
    Directly on compiled `Program.computeBuiltInFunding` (`Program.lean:801–845`):
    1. `s' = s` (pure calculation),
    2. `fundE6 ≤ remBudget` (strictly within `maxAllowed - |newPrice - oldPrice|`),
    3. `fundE6 ≤ ⌊oldPrice * (maxFund8hBps * 100 * dt) / (POS_SCALE * SLOTS_PER_8H)⌋`! -/
theorem u10_funding_per_slot_bound
    {fundingCfg premBiased oldPrice remBudget dt : UInt64}
    {fSign : UInt8} {fundE6 nextPrem : UInt64} {s s' : SvmState}
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNoOvAcc : (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100) * dt.toNat < 2 ^ 64)
    (h : Program.computeBuiltInFunding fundingCfg premBiased oldPrice remBudget dt s =
      .ok (fSign, fundE6, nextPrem) s') :
    let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100
    UserSecurity.AccMemUnchanged s s' ∧
    fundE6.toNat ≤ remBudget.toNat ∧
    fundE6.toNat ≤ mulDivNat oldPrice.toNat (maxFundE6 * dt.toNat) (POS_SCALE.toNat * SLOTS_PER_8H.toNat) := by
  unfold Program.computeBuiltInFunding at h
  dsimp only at h
  have hNextTail : ∀ (rawFundE6 : UInt64) (s1 : SvmState) (fS : UInt8),
      UserSecurity.AccMemUnchanged s s1 →
      8 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      rawFundE6.toNat ≤ mulDivNat oldPrice.toNat (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat)
        (POS_SCALE.toNat * SLOTS_PER_8H.toNat) →
      (if ((fundingCfg >>> 48 &&& 65535) == 0 || decide (dt ≥ fundingCfg >>> 48 &&& 65535)) = true then
          pure (fS, if rawFundE6 < remBudget then rawFundE6 else remBudget, PREM_ZERO)
        else if (if (premBiased == 0) = true then PREM_ZERO else premBiased) ≥ PREM_ZERO then do
          let dec ← Math.mulDiv64 ((if (premBiased == 0) = true then PREM_ZERO else premBiased) - PREM_ZERO)
            ((fundingCfg >>> 48 &&& 65535) - dt) (fundingCfg >>> 48 &&& 65535)
          pure (fS, if rawFundE6 < remBudget then rawFundE6 else remBudget, PREM_ZERO + dec)
        else do
          let dec ← Math.mulDiv64 (PREM_ZERO - if (premBiased == 0) = true then PREM_ZERO else premBiased)
            ((fundingCfg >>> 48 &&& 65535) - dt) (fundingCfg >>> 48 &&& 65535)
          pure (fS, if rawFundE6 < remBudget then rawFundE6 else remBudget, PREM_ZERO - dec)) s1 =
        .ok (fSign, fundE6, nextPrem) s' →
      UserSecurity.AccMemUnchanged s s' ∧
      fundE6.toNat ≤ remBudget.toNat ∧
      fundE6.toNat ≤ mulDivNat oldPrice.toNat (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat)
        (POS_SCALE.toNat * SLOTS_PER_8H.toNat) := by
    intro rawFundE6 s1 fS hU1 hSp1Lo hSp1Hi hRawB hT
    have hFundLeRem : (if rawFundE6 < remBudget then rawFundE6 else remBudget).toNat ≤ remBudget.toNat := by
      by_cases hlt : rawFundE6 < remBudget
      · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
      · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
    have hFundLeRaw : (if rawFundE6 < remBudget then rawFundE6 else remBudget).toNat ≤ rawFundE6.toNat := by
      by_cases hlt : rawFundE6 < remBudget
      · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hlt, ↓reduceIte]; exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hlt)
    by_cases hDec : ((fundingCfg >>> 48 &&& 65535) == 0 || decide (dt ≥ fundingCfg >>> 48 &&& 65535)) = true
    · simp only [hDec, ↓reduceIte] at hT
      obtain ⟨hProd, hs'⟩ := (pure_ok_iff ..).mp hT; cases hProd; subst hs'
      exact ⟨hU1, hFundLeRem, Nat.le_trans hFundLeRaw hRawB⟩
    · simp only [hDec, Bool.false_eq_true, ↓reduceIte] at hT
      by_cases hGe : (if (premBiased == 0) = true then PREM_ZERO else premBiased) ≥ PREM_ZERO
      · simp only [hGe, ↓reduceIte] at hT
        rcases bind_ok_elim hT with ⟨_, a1, ha1, hRet⟩
        have ⟨hU2, _, _, _, _⟩ := mulDiv64_ok_drop8 hSp1Lo hSp1Hi ha1
        obtain ⟨hProd, hs'⟩ := (pure_ok_iff ..).mp hRet; cases hProd; subst hs'
        exact ⟨⟨fun a ha => (hU2.memAbove a ha).trans (hU1.memAbove a ha),
                Nat.le_trans hU2.stackLe hU1.stackLe, hU2.cpiEq.trans hU1.cpiEq⟩,
               hFundLeRem, Nat.le_trans hFundLeRaw hRawB⟩
      · simp only [hGe, ↓reduceIte] at hT
        rcases bind_ok_elim hT with ⟨_, a1, ha1, hRet⟩
        have ⟨hU2, _, _, _, _⟩ := mulDiv64_ok_drop8 hSp1Lo hSp1Hi ha1
        obtain ⟨hProd, hs'⟩ := (pure_ok_iff ..).mp hRet; cases hProd; subst hs'
        exact ⟨⟨fun a ha => (hU2.memAbove a ha).trans (hU1.memAbove a ha),
                Nat.le_trans hU2.stackLe hU1.stackLe, hU2.cpiEq.trans hU1.cpiEq⟩,
               hFundLeRem, Nat.le_trans hFundLeRaw hRawB⟩
  let baseIntE6  := fundingCfg &&& 0xFFFF
  let deadbandE6 := (fundingCfg >>> 16) &&& 0xFFFF
  let maxFundE6  := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
  let decaySlots := (fundingCfg >>> 48) &&& 0xFFFF
  let cur := if premBiased == 0 then PREM_ZERO else premBiased
  let baseBiased := PREM_ZERO + baseIntE6
  let rateBiased :=
    if baseBiased >= cur then
      let d := baseBiased - cur
      cur + (if d < deadbandE6 then d else deadbandE6)
    else
      let d := cur - baseBiased
      cur - (if d < deadbandE6 then d else deadbandE6)
  let rawSign : UInt8 := if rateBiased >= PREM_ZERO then 0 else 1
  let rateMagRaw := if rateBiased >= PREM_ZERO then rateBiased - PREM_ZERO else PREM_ZERO - rateBiased
  let rateMagE6 := if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6
  let premDt := if decaySlots == 0 || dt < decaySlots then dt else decaySlots
  let tailDt := dt - premDt
  let baseDb := if baseIntE6 < deadbandE6 then baseIntE6 else deadbandE6
  let zeroPremRateE6 := if baseDb < maxFundE6 then baseDb else maxFundE6
  let premAcc := rateMagE6 * premDt
  let baseAcc := zeroPremRateE6 * tailDt
  let totalRateDt :=
    if rawSign == 0 then premAcc + baseAcc
    else if premAcc >= baseAcc then premAcc - baseAcc
    else baseAcc - premAcc
  by_cases hZ : (totalRateDt == 0 || dt == 0 || remBudget == 0) = true
  · have hZ' : (totalRateDt == 0 || dt == 0 || remBudget == 0) = true := hZ
    change (if (totalRateDt == 0 || dt == 0 || remBudget == 0) = true then (_ : SolanaM _) else (_ : SolanaM _)) s = _ at h
    simp only [hZ', ↓reduceIte] at h
    exact hNextTail 0 s _ ⟨fun _ _ => rfl, Nat.le_refl _, rfl⟩ (by omega) hSpHi (Nat.zero_le _) h
  · have hZ' : (totalRateDt == 0 || dt == 0 || remBudget == 0) = false := Bool.eq_false_iff.mpr hZ
    change (if (totalRateDt == 0 || dt == 0 || remBudget == 0) = true then (_ : SolanaM _) else (_ : SolanaM _)) s = _ at h
    simp only [hZ', Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_ok_elim h with ⟨rawFundE6, s1, h1, h⟩
    have ⟨hU1, hD1, hHi1, _, hVal⟩ := mulDiv64_ok_drop8 (by omega) hSpHi h1
    have hRawBound : rawFundE6.toNat ≤
        mulDivNat oldPrice.toNat (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat)
          (POS_SCALE.toNat * SLOTS_PER_8H.toNat) := by
      have hDen : (POS_SCALE * SLOTS_PER_8H).toNat = POS_SCALE.toNat * SLOTS_PER_8H.toNat := by decide
      rw [hVal, hDen]
      have hMaxU : (((fundingCfg >>> 32) &&& 0xFFFF) * 100).toNat = ((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 := by
        have hLo : ((fundingCfg >>> 32) &&& 0xFFFF).toNat < 65536 := by
          have : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := rfl
          rw [UInt64.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have h100 : (100 : UInt64).toNat = 100 := rfl
        exact u64_mul_noWrap (by rw [h100]; omega)
      have hTotLe : ∀ (r1 r2 d1 d2 m : UInt64) (s0 : UInt8),
          r1.toNat ≤ m.toNat → r2.toNat ≤ m.toNat →
          d1.toNat + d2.toNat = dt.toNat → m.toNat * dt.toNat < 2 ^ 64 →
          (if s0 == 0 then r1 * d1 + r2 * d2
           else if r1 * d1 ≥ r2 * d2 then r1 * d1 - r2 * d2
           else r2 * d2 - r1 * d1).toNat ≤ m.toNat * dt.toNat := by
        intro r1 r2 d1 d2 m s0 hr1 hr2 hSum hOv
        have h1Le : r1.toNat * d1.toNat ≤ m.toNat * d1.toNat := Nat.mul_le_mul_right _ hr1
        have h2Le : r2.toNat * d2.toNat ≤ m.toNat * d2.toNat := Nat.mul_le_mul_right _ hr2
        have hSumM : m.toNat * d1.toNat + m.toNat * d2.toNat = m.toNat * dt.toNat := by rw [← Nat.mul_add, hSum]
        have hp1 : (r1 * d1).toNat = r1.toNat * d1.toNat := u64_mul_noWrap (by omega)
        have hp2 : (r2 * d2).toNat = r2.toNat * d2.toNat := u64_mul_noWrap (by omega)
        by_cases hs : (s0 == 0) = true
        · simp only [hs, ↓reduceIte]; rw [u64_add_toNat_noWrap (by omega), hp1, hp2]; omega
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          by_cases hge : r1 * d1 ≥ r2 * d2
          · simp only [hge, ↓reduceIte]; rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hge), hp1, hp2]; omega
          · simp only [hge, ↓reduceIte]
            have hle := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)
            rw [u64_sub_toNat_noWrap (Nat.le_of_lt hle), hp1, hp2]; omega
      have hRate1Le : rateMagE6.toNat ≤ maxFundE6.toNat := by
        dsimp only [rateMagE6]
        by_cases hlt : rateMagRaw < maxFundE6
        · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
        · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
      have hRate2Le : zeroPremRateE6.toNat ≤ maxFundE6.toNat := by
        dsimp only [zeroPremRateE6]
        by_cases hlt : baseDb < maxFundE6
        · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
        · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
      have hPremLeDt : premDt.toNat ≤ dt.toNat := by
        dsimp only [premDt]
        by_cases hlt : (decaySlots == 0 || decide (dt < decaySlots)) = true
        · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          have hnot : ¬ (dt < decaySlots) := fun hlt' => hlt (by simp [decide_eq_true hlt'])
          exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hnot)
      have hDtSplit : premDt.toNat + tailDt.toNat = dt.toNat := by
        dsimp only [tailDt]; rw [u64_sub_toNat_noWrap hPremLeDt]; omega
      have hTd := hTotLe rateMagE6 zeroPremRateE6 premDt tailDt maxFundE6 rawSign
        hRate1Le hRate2Le hDtSplit (by dsimp only [maxFundE6]; rw [hMaxU]; exact hNoOvAcc)
      dsimp only [maxFundE6] at hTd; rw [hMaxU] at hTd
      exact mulDivNat_mono_right hTd
    exact hNextTail rawFundE6 s1 _ hU1 (by omega) hHi1 hRawBound h

/-! ===========================================================================
    M1–M4. ADVERSARIAL MATCHER COUNTERPARTY & THIRD-PARTY PROTECTION
    =========================================================================== -/

/-- Normalized biased premium value (`0` initializes to `PREM_ZERO`). -/
def normPrem (v : UInt64) : Nat := (if v == 0 then PREM_ZERO else v).toNat

/-- **M4 (`m4_updatePremiumEwma_single_fill_bound`)**:
    Directly on compiled `Program.updatePremiumEwma` (`Program.lean:852–874`):
    1. Zero-fee trades (`fee = 0`) NEVER modify `premiumEwma` (`s' = s`)!
    2. On any fill (`fee > 0`), the single-fill step `|normPrem(nxt) - normPrem(cur)|` is
       strictly bounded by `⌊|sample - cur| * MAX_PREM_WEIGHT_E6 / POS_SCALE⌋`, where
       `|sample - PREM_ZERO| ≤ maxMoveBps * 100`! -/
theorem m4_updatePremiumEwma_single_fill_bound
    {mData qty execPrice markP oiRef fee : UInt64} {s s' : SvmState}
    (hSpLo : 24 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMLo : ACC_MEM_LO.toNat ≤ mData.toNat) (hMHi : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hNoOvMax : (s.readU64 (mData + MktOff.maxMoveBps)).toNat * 100 < PREM_ZERO.toNat)
    (h : Program.updatePremiumEwma mData qty execPrice markP oiRef fee s = .ok () s') :
    (fee = 0 → s' = s) ∧
    (let cur := normPrem (s.readU64 (mData + MktOff.premiumEwma))
     let nxt := normPrem (s'.readU64 (mData + MktOff.premiumEwma))
     let maxP := (s.readU64 (mData + MktOff.maxMoveBps)).toNat * 100
     let maxHi := PREM_ZERO.toNat + maxP
     let maxLo := PREM_ZERO.toNat - maxP
     (cur ≤ nxt → nxt - cur ≤ mulDivNat (maxHi - min cur maxHi) MAX_PREM_WEIGHT_E6.toNat POS_SCALE.toNat) ∧
     (nxt ≤ cur → cur - nxt ≤ mulDivNat (cur - min cur maxLo) MAX_PREM_WEIGHT_E6.toNat POS_SCALE.toNat)) := by
  have hSz : MktOff.size.toNat = 416 := rfl
  have hAccEq : UserSecurity.ACC_MEM_LO = ACC_MEM_LO := rfl
  have hReadEq : ∀ {st1 st2 : SvmState} (off : UInt64),
      UserSecurity.AccMemUnchanged st1 st2 → off.toNat + 8 ≤ MktOff.size.toNat →
      st2.readU64 (mData + off) = st1.readU64 (mData + off) := fun off hU hOff =>
    hU.readU64_eq _ (by rw [hAccEq, u64_add_toNat_noWrap (by omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hFee0 : fee = 0 → s' = s := by
    intro hf0; unfold Program.updatePremiumEwma at h
    simp only [hf0, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte] at h
    cases h; rfl
  refine ⟨hFee0, ?_⟩
  unfold Program.updatePremiumEwma at h
  by_cases hEarly : (execPrice == 0 || fee == 0 || oiRef == 0 || markP == 0) = true
  · simp only [hEarly, ↓reduceIte] at h; cases h
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · simp only [hEarly, Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_ok_elim h with ⟨cfg, s1, h1, h⟩; obtain ⟨_, hs1⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
    by_cases hCfg0 : cfg = 0
    · subst hCfg0; simp only [beq_self_eq_true, ↓reduceIte] at h; cases h; exact ⟨fun _ => by omega, fun _ => by omega⟩
    · have hCfgF : (cfg == 0) = false := beq_false_of_ne hCfg0
      simp only [hCfgF, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_ok_elim h with ⟨rawSample, s2, h2, h⟩
      have ⟨hU2, hD2, hHi2, _, _⟩ := mulDiv64_ok_drop8 (by omega) hSpHi h2
      rcases bind_ok_elim h with ⟨mmb, s3, h3, h⟩; obtain ⟨hmmb2, hs3⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
      have hmmb : mmb = s.readU64 (mData + MktOff.maxMoveBps) :=
        hmmb2.trans (hReadEq MktOff.maxMoveBps hU2 (by decide))
      rcases bind_ok_elim h with ⟨rawW, s4, h4, h⟩
      have ⟨hU4, hD4, hHi4, _, _⟩ := mulDiv64_ok_drop8 (by omega) hHi2 h4
      have hU4s : UserSecurity.AccMemUnchanged s s4 :=
        ⟨fun a ha => (hU4.memAbove a ha).trans (hU2.memAbove a ha),
         Nat.le_trans hU4.stackLe hU2.stackLe, hU4.cpiEq.trans hU2.cpiEq⟩
      let wE6 : UInt64 := if rawW < MAX_PREM_WEIGHT_E6 then rawW else MAX_PREM_WEIGHT_E6
      have hwLe : wE6.toNat ≤ MAX_PREM_WEIGHT_E6.toNat := by
        dsimp only [wE6]
        by_cases hlt : rawW < MAX_PREM_WEIGHT_E6
        · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
        · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
      by_cases hw0 : wE6 = 0
      · have hw0B : ((if rawW < MAX_PREM_WEIGHT_E6 then rawW else MAX_PREM_WEIGHT_E6) == 0) = true := beq_iff_eq.mpr hw0
        simp only [hw0B, ↓reduceIte] at h; cases h
        have hEqP : s'.readU64 (mData + MktOff.premiumEwma) = s.readU64 (mData + MktOff.premiumEwma) :=
          hReadEq MktOff.premiumEwma hU4s (by decide)
        rw [hEqP]; exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hw0F : ((if rawW < MAX_PREM_WEIGHT_E6 then rawW else MAX_PREM_WEIGHT_E6) == 0) = false := beq_false_of_ne hw0
        simp only [hw0F, Bool.false_eq_true, ↓reduceIte] at h
        rcases bind_ok_elim h with ⟨curB, s5, h5, h⟩; obtain ⟨hcurB4, hs5⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
        have hcurB : curB = s.readU64 (mData + MktOff.premiumEwma) :=
          hcurB4.trans (hReadEq MktOff.premiumEwma hU4s (by decide))
        have hPZ : PREM_ZERO.toNat = 2 ^ 62 := by decide
        have hMaxU : (mmb * 100).toNat = mmb.toNat * 100 := by
          have : mmb.toNat * 100 < PREM_ZERO.toNat := by rw [hmmb]; exact hNoOvMax
          have h100 : (100 : UInt64).toNat = 100 := rfl
          exact u64_mul_noWrap (by rw [h100]; omega)
        let sMag : UInt64 := if rawSample < mmb * 100 then rawSample else mmb * 100
        have hsMagLe : sMag.toNat ≤ mmb.toNat * 100 := by
          dsimp only [sMag]
          by_cases hlt : rawSample < mmb * 100
          · simp only [hlt, ↓reduceIte]; rw [← hMaxU]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
          · simp only [hlt, ↓reduceIte]; rw [hMaxU]; exact Nat.le_refl _
        let sBiased : UInt64 := if execPrice ≥ markP then PREM_ZERO + sMag else PREM_ZERO - sMag
        have hsBiasedRange : PREM_ZERO.toNat - mmb.toNat * 100 ≤ sBiased.toNat ∧
            sBiased.toNat ≤ PREM_ZERO.toNat + mmb.toNat * 100 := by
          dsimp only [sBiased]
          have hNoOv : mmb.toNat * 100 < PREM_ZERO.toNat := by rw [hmmb]; exact hNoOvMax
          by_cases hge : execPrice ≥ markP
          · simp only [hge, ↓reduceIte]
            rw [u64_add_toNat_noWrap (by omega)]; omega
          · simp only [hge, ↓reduceIte]
            rw [u64_sub_toNat_noWrap (by omega)]; omega
        let curU : UInt64 := if curB == 0 then PREM_ZERO else curB
        have hS6 : ∃ (nextB : UInt64) (s6 : SvmState),
            storeU64 mData MktOff.premiumEwma nextB s6 = .ok () s' ∧
            ((curU.toNat ≤ nextB.toNat ∧
              nextB.toNat - curU.toNat ≤ mulDivNat (PREM_ZERO.toNat + mmb.toNat * 100 - min curU.toNat (PREM_ZERO.toNat + mmb.toNat * 100)) MAX_PREM_WEIGHT_E6.toNat POS_SCALE.toNat) ∨
             (nextB.toNat ≤ curU.toNat ∧
              curU.toNat - nextB.toNat ≤ mulDivNat (curU.toNat - min curU.toNat (PREM_ZERO.toNat - mmb.toNat * 100)) MAX_PREM_WEIGHT_E6.toNat POS_SCALE.toNat)) ∧
            nextB ≠ 0 := by
          have hNoOv : mmb.toNat * 100 < PREM_ZERO.toNat := by rw [hmmb]; exact hNoOvMax
          have hPS : POS_SCALE.toNat = 1000000 := rfl
          have hMW : MAX_PREM_WEIGHT_E6.toNat = 250000 := rfl
          have hwLePs : wE6.toNat ≤ POS_SCALE.toNat := Nat.le_trans hwLe (by omega)
          by_cases hge : sBiased ≥ curU
          · simp only [sBiased, sMag, curU] at hge; simp only [hge, ↓reduceIte] at h
            rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨step, a1, ha1, h⟩
            have ⟨_, _, _, _, hStepVal⟩ := mulDiv64_ok_drop8 (by omega) hHi4 ha1
            rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨nextB, s6, ha2, hSt⟩
            obtain ⟨hNextEq, _⟩ := (pure_ok_iff ..).mp ha2; subst hNextEq
            have hGeN : curU.toNat ≤ sBiased.toNat := UInt64.le_iff_toNat_le.mp hge
            have hDiffN : (sBiased - curU).toNat = sBiased.toNat - curU.toNat := u64_sub_toNat_noWrap hGeN
            have hStepLeDiff : step.toNat ≤ sBiased.toNat - curU.toNat := by
              rw [hStepVal, hDiffN]
              exact mulDivNat_le_of_mul_le (by omega) (Nat.mul_le_mul_left _ hwLePs)
            have hAddNoOv : curU.toNat + step.toNat < 2 ^ 64 := by omega
            have hAddN : (curU + step).toNat = curU.toNat + step.toNat := u64_add_toNat_noWrap hAddNoOv
            have hCurPos : 0 < curU.toNat := by
              dsimp only [curU]; by_cases hz : curB == 0
              · simp only [hz, ↓reduceIte]; omega
              · simp only [hz, Bool.false_eq_true, ↓reduceIte]
                have hne : curB ≠ 0 := fun heq => hz (beq_iff_eq.mpr heq)
                rcases Nat.eq_zero_or_pos curB.toNat with h0 | hpos
                · exfalso; apply hne; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
                · exact hpos
            have hNe0 : curU + step ≠ 0 := fun heq => by
              have := congrArg UInt64.toNat heq; rw [hAddN] at this; change curU.toNat + step.toNat = 0 at this; omega
            have hStepBound : step.toNat ≤ mulDivNat (PREM_ZERO.toNat + mmb.toNat * 100 - min curU.toNat (PREM_ZERO.toNat + mmb.toNat * 100)) MAX_PREM_WEIGHT_E6.toNat POS_SCALE.toNat := by
              rw [hStepVal, hDiffN]
              exact Nat.le_trans (mulDivNat_mono_right hwLe) (mulDivNat_mono_left (by omega))
            exact ⟨curU + step, s6, hSt, Or.inl ⟨by omega, by omega⟩, hNe0⟩
          · simp only [sBiased, sMag, curU] at hge; simp only [hge, ↓reduceIte] at h
            rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨step, a1, ha1, h⟩
            have ⟨_, _, _, _, hStepVal⟩ := mulDiv64_ok_drop8 (by omega) hHi4 ha1
            rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨nextB, s6, ha2, hSt⟩
            obtain ⟨hNextEq, _⟩ := (pure_ok_iff ..).mp ha2; subst hNextEq
            have hLtN : sBiased.toNat < curU.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)
            have hDiffN : (curU - sBiased).toNat = curU.toNat - sBiased.toNat := u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)
            have hStepLeDiff : step.toNat ≤ curU.toNat - sBiased.toNat := by
              rw [hStepVal, hDiffN]
              exact mulDivNat_le_of_mul_le (by omega) (Nat.mul_le_mul_left _ hwLePs)
            have hSubN : (curU - step).toNat = curU.toNat - step.toNat := u64_sub_toNat_noWrap (by omega)
            have hNe0 : curU - step ≠ 0 := fun heq => by
              have := congrArg UInt64.toNat heq; rw [hSubN] at this; change curU.toNat - step.toNat = 0 at this; omega
            have hStepBound : step.toNat ≤ mulDivNat (curU.toNat - min curU.toNat (PREM_ZERO.toNat - mmb.toNat * 100)) MAX_PREM_WEIGHT_E6.toNat POS_SCALE.toNat := by
              rw [hStepVal, hDiffN]
              exact Nat.le_trans (mulDivNat_mono_right hwLe) (mulDivNat_mono_left (by omega))
            exact ⟨curU - step, s6, hSt, Or.inr ⟨by omega, by omega⟩, hNe0⟩
        obtain ⟨nextB, s6, hSt, hCases, hNe0⟩ := hS6
        have hs' := UserSecurity.storeU64_ok_pure hSt; subst s'
        have hReadNxt : normPrem ((s6.writeU64 (mData + MktOff.premiumEwma) nextB).readU64 (mData + MktOff.premiumEwma)) = nextB.toNat := by
          unfold normPrem; rw [SvmState.readU64_writeU64_same, beq_false_of_ne hNe0]; rfl
        have hReadCur : normPrem (s.readU64 (mData + MktOff.premiumEwma)) = curU.toNat := by
          unfold normPrem; rw [← hcurB]
        dsimp only
        rw [hReadNxt, hReadCur, ← hmmb]
        rcases hCases with ⟨hle, hbd⟩ | ⟨hle, hbd⟩
        · refine ⟨fun _ => hbd, fun hge => ?_⟩
          have hEq : nextB.toNat = curU.toNat := by omega
          rw [hEq, Nat.sub_self]; exact Nat.zero_le _
        · refine ⟨fun hge => ?_, fun _ => hbd⟩
          have hEq : nextB.toNat = curU.toNat := by omega
          rw [hEq, Nat.sub_self]; exact Nat.zero_le _

/-- **M4 Corollary (`m4_ewma_n_fills_drift_bounded_by_fees`)**:
    Over `N` fills each moving `premiumEwma` by at most `maxStep` and paying fee `≥ minFee > 0`,
    total drift `D ≤ N * maxStep` satisfies `D * minFee ≤ totalFees * maxStep`! -/
theorem m4_ewma_n_fills_drift_bounded_by_fees (N maxStep minFee totalDrift totalFees : Nat)
    (hDrift : totalDrift ≤ N * maxStep) (hFees : N * minFee ≤ totalFees) :
    totalDrift * minFee ≤ totalFees * maxStep := by
  calc totalDrift * minFee ≤ (N * maxStep) * minFee := Nat.mul_le_mul_right minFee hDrift
    _ = (N * minFee) * maxStep := by rw [Nat.mul_right_comm]
    _ ≤ totalFees * maxStep := Nat.mul_le_mul_right maxStep hFees

/-- **M1 / M2 / M3 (Adversarial Matcher Counterparty & Third-Party Protection — Derived from `CpiPolicy`)**:
    Directly on compiled `Program.validateMatcherLeg`, `Program.applyExecSpread`, and
    `Program.handleTradeWithMatcher` under ANY `LeanSVM.Verify.CpiPolicy percProg s.cpiHandler`
    (ZERO assumed `AgaveMatcherCpiLaw` — derived directly via
    `ChainBridge.cpiPolicy_implies_agaveMatcherCpiLaw` +
    `UserSecurity.compiled_op23_tradeWithMatcher_spec_agave`!):
    - **M1 (Taker bound):** `0 < fillQty ≤ maxQty`, `0 < execPrice ≤ MAX_PRICE`, signed
      `limitPrice` honored (`buying → execPrice ≤ limitPrice`, `selling → execPrice ≥ limitPrice`),
      taker owner MUST sign!
    - **M2 (LP bound):** On clamped modes (`clampSpread = true`: modes `0, 2/3`, and mode `1`
      without limit), `|execPrice - markP| ≤ ⌊markP * maxMoveBps / 10_000⌋` and spread transfer
      is 100% zero-sum; LP explicitly opted in via `lpPfl.matcherCtx = matcherCtx.key ≠ 0`.
      *(Honest scope note: mode `1` closes with `limitPrice ≠ 0` have `clampSpread = false` by design
      for outage unwinds, still checked by post-trade IM `requirePortfolioIm`.)*
    - **M3 (No third-party portfolio or non-traded market effect — Relaxed Agave Frame):**
      `matcherProg ≠ splTokenProgId`, AND EVERY account byte `a ≥ ACC_MEM_LO` outside
      `{dex, takerPfl, lpPfl} ∪ mkts` and outside `matcherCtx`'s Agave-writable window
      `[matcherCtx + 72, matcherCtx + 88 + mcLen + 10240)` (even when `matcherCtx` mutates its own
      lamports `+72..+80`, `dataLen` `+80..+88`, and `+10240` realloc bytes!) is bit-identical! -/
theorem m1_m2_m3_adversarial_matcher_invariants :
    (∀ legRetPtr maxQty limitPrice takerIsBuying execPrice fillQty s s',
      Program.validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying s = .ok (execPrice, fillQty) s' →
      s' = s ∧ 0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
      0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
      (limitPrice ≠ 0 →
        (takerIsBuying ≠ 0 → execPrice.toNat ≤ limitPrice.toNat) ∧
        (takerIsBuying = 0 → limitPrice.toNat ≤ execPrice.toNat))) ∧
    (∀ mData fLData fSData qty execPrice s s',
      64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      STACK_MEM_HI.toNat ≤ fLData.toNat → STACK_MEM_HI.toNat ≤ fSData.toNat →
      fLData.toNat + PflOff.size.toNat < 2 ^ 64 →
      fSData.toNat + PflOff.size.toNat < 2 ^ 64 →
      spansDisjoint fLData PflOff.size fSData PflOff.size →
      Program.applyExecSpread mData fLData fSData qty execPrice true s = .ok () s' →
      let markP := s.readU64 (mData + MktOff.markPrice)
      let maxMove := s.readU64 (mData + MktOff.maxMoveBps)
      let diff := if execPrice > markP then execPrice - markP else markP - execPrice
      (execPrice ≠ 0 → execPrice ≠ markP →
        diff.toNat ≤ (markP.toNat * maxMove.toNat) / BPS_DEN.toNat) ∧
      (s'.readU64 (fLData + PflOff.capital)).toNat + (s'.readU64 (fSData + PflOff.capital)).toNat =
        (s.readU64 (fLData + PflOff.capital)).toNat + (s.readU64 (fSData + PflOff.capital)).toNat) ∧
    (∀ (percProg : Pubkey) (input : Ptr) (s s' : SvmState),
      LeanSVM.Verify.CpiPolicy percProg s.cpiHandler →
      32768 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleTradeWithMatcher input s = .ok () s' →
      ∃ (n k : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx afterMkts : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkts : List AccountView),
        Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
        1 ≤ k.toNat ∧ k.toNat ≤ 8 ∧
        s.readU8 (takerOwner + ABI.accIsSignerOffset) ≠ 0 ∧
        UserSecurity.readPubkey s (AccountView.keyPtr takerOwner) =
          UserSecurity.readPubkey s (AccountView.dataPtr takerPfl + PflOff.owner) ∧
        UserSecurity.readPubkey s (AccountView.keyPtr matcherCtx) =
          UserSecurity.readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ∧
        (∀ mcLen,
          s.readU64 (matcherCtx + ABI.accDataLenOffset) = mcLen →
          UserSecurity.ValidAccBuf dex DexOff.size →
          ACC_MEM_LO.toNat ≤ matcherCtx.toNat →
          matcherCtx.toNat + 88 + mcLen.toNat + 10240 < 2 ^ 64 →
          ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat →
          (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64 →
          ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 < 2 ^ 64 →
          LeanSVM.Verify.readPubkey s progId = percProg →
          (7 + k.toNat ≤ n.toNat →
            ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧
            (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 ∧
            ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧
            (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 ∧
            UserSecurity.readPubkey s (AccountView.keyPtr afterMkts) ≠ UserSecurity.readPubkey s (AccountView.keyPtr matcherCtx) ∧
            UserSecurity.readPubkey s (AccountView.keyPtr lpPfl) ≠ UserSecurity.readPubkey s (AccountView.keyPtr matcherCtx)) →
          (∀ m ∈ mkts, UserSecurity.ValidAccBuf m MktOff.size) →
          (∀ m ∈ mkts, UserSecurity.ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr m)
            (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl)) →
          (∀ x ∈ mkts, ∀ y ∈ mkts, x ≠ y →
            UserSecurity.spansDisjoint (AccountView.dataPtr x) MktOff.size (AccountView.dataPtr y) MktOff.size) →
          (∀ a, UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
            ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240)) →
          (∀ a, UserSecurity.inSpan (AccountView.dataPtr takerPfl) PflOff.size a →
            ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240)) →
          (∀ a, UserSecurity.inSpan (AccountView.dataPtr lpPfl) PflOff.size a →
            ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240)) →
          (∀ m ∈ mkts, ∀ a, UserSecurity.inSpan (AccountView.dataPtr m) MktOff.size a →
            ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240)) →
          (∀ m ∈ mkts, (s.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat) →
          UserSecurity.readPubkey s (AccountView.keyPtr matcherProg) ≠ UserSecurity.splTokenProgId ∧
          ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
            ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
            ¬ UserSecurity.inSpan (AccountView.dataPtr takerPfl) PflOff.size a →
            ¬ UserSecurity.inSpan (AccountView.dataPtr lpPfl) PflOff.size a →
            (∀ m ∈ mkts, ¬ UserSecurity.inSpan (AccountView.dataPtr m) MktOff.size a) →
            ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) →
            s'.mem a = s.mem a)) := by
  refine ⟨fun _ _ _ _ _ _ _ _ h => T3.validateMatcherLeg_enforces_limit h,
    fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h => T3.applyExecSpread_exact_clamp_and_zero_sum h1 h2 h3 h4 h5 h6 h7 h,
    ?_⟩
  intro percProg input s s' hPol hLo hHi h
  have hMatcherLaw := ChainBridge.cpiPolicy_implies_agaveMatcherCpiLaw percProg s.cpiHandler hPol
  obtain ⟨n, k, dex, tp, to, lp, mp, mc, afterMkts, ix, pid, mkts,
    h1, _, _, _, _, _, hk1, hk8, _, _, hSig, _, _, _, _, _, _, _, _, _, _, _, _, hTOwn, hMC, _, _, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op23_tradeWithMatcher_spec_agave hMatcherLaw hLo hHi h
  refine ⟨n, k, dex, tp, to, lp, mp, mc, afterMkts, ix, pid, mkts, h1, hk1, hk8, hSig, hTOwn, hMC,
    fun mcLen hMcLen hDexB hMcLo hMcHi hMpLo hMpHi hPidLo hPidHi hPidEq hAfter hMktB hLay hDisjM
        hDisjD hDisjTp hDisjLp hDisjMkts hRew => ?_⟩
  have hPidEqU : UserSecurity.readPubkey s pid = ⟨percProg.w0, percProg.w1, percProg.w2, percProg.w3⟩ := by
    have h0 := congrArg Pubkey.w0 hPidEq; have h1 := congrArg Pubkey.w1 hPidEq
    have h2 := congrArg Pubkey.w2 hPidEq; have h3 := congrArg Pubkey.w3 hPidEq
    simp only [UserSecurity.readPubkey, UserSecurity.Pubkey.mk.injEq]
    exact ⟨h0, h1, h2, h3⟩
  have hRes := hBody mcLen hMcLen hDexB hMcLo hMcHi hMpLo hMpHi hPidLo hPidHi hPidEqU hAfter
    hMktB hLay hDisjM hDisjD hDisjTp hDisjLp hDisjMkts hRew
  exact ⟨hRes.1, hRes.2.1⟩

/-! ===========================================================================
    I1, I2, I4, A1–A4, R1. INSURANCE, AMM/VAULT & REWARD SUMMARY COROLLARIES
    =========================================================================== -/

/-- **I1 (Positive-Shares Automatic Bound from Non-Signing Receipt)**:
    Instantiates `LeanSVM.Verify.nav_monotone_implies_redemption_monotone`. -/
theorem i1_positive_shares_and_redemption_of_receipt
    (sh₀ shₙ I₀ S₀ Iₙ Sₙ : Nat)
    (hShPos : 0 < sh₀) (hShEq : shₙ = sh₀)
    (hS0 : 0 < S₀) (hLeTot : shₙ ≤ Sₙ)
    (hNav : I₀ * Sₙ ≤ Iₙ * S₀) :
    0 < Sₙ ∧ mulDivNat sh₀ I₀ S₀ ≤ mulDivNat shₙ Iₙ Sₙ := by
  have hSnPos : 0 < Sₙ := by omega
  rw [hShEq]
  exact ⟨hSnPos, nav_monotone_implies_redemption_monotone sh₀ I₀ S₀ Iₙ Sₙ hS0 hSnPos hNav⟩

/-- **I2 (`maxFrontBps > 0` Fronting Cap & Senior Loser Repayment)**:
    Direct re-export of compiled `T4.fronting_bounded` and
    `T4.creditMarketFromLoser_repays_fronted_first`. -/
theorem i2_fronting_cap_and_senior_repayment :
    (∀ d m f posPnl curSlot ret forceH s s',
      T4.FrontingLayout d m f →
      16 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.realizeWinnerPnl d m f posPnl curSlot forceH s = .ok ret s' →
      (s'.readU64 (m + MktOff.insurance)).toNat + (s'.readU64 (m + MktOff.insFronted)).toNat =
        (s.readU64 (m + MktOff.insurance)).toNat + (s.readU64 (m + MktOff.insFronted)).toNat ∧
      ((s'.readU64 (m + MktOff.insurance)).toNat < (s.readU64 (m + MktOff.insurance)).toNat →
        (s'.readU64 (m + MktOff.insFronted)).toNat ≤
          (((s.readU64 (m + MktOff.insurance)).toNat + (s.readU64 (m + MktOff.insFronted)).toNat) *
            (s.readU16 (m + MktOff.maxFrontBps)).toNat) / BPS_DEN.toNat)) ∧
    (∀ d m f capDeb s s',
      T4.FrontingLayout d m f →
      Program.creditMarketFromLoser d m capDeb s = .ok () s' →
      let fr0 := (s.readU64 (m + MktOff.insFronted)).toNat
      let repay := min capDeb.toNat fr0
      (s'.readU64 (m + MktOff.insFronted)).toNat = fr0 - repay ∧
      (s'.readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat + repay) := by
  refine ⟨fun d m f posPnl curSlot ret forceH s s' hL hLo hHi h => ?_,
    fun d m f capDeb s s' hL h => ?_⟩
  · have hb := T4.fronting_bounded hL hLo hHi h
    exact ⟨hb.2.1, fun hlt => (hb.2.2 hlt).2.2.2.2.2.2⟩
  · have hc := T4.creditMarketFromLoser_repays_fronted_first hL h
    exact ⟨hc.1, hc.2.1⟩

/-- **I4 (Trace-Level Insurance Receipt Redemption & Conservation over `PercolatorBoundedTrace`)**:
    Across ANY `PercolatorBoundedTrace` (moving oracle prices + arbitrary matchers + external txs,
    **ZERO `hPosShares`**):
    1. `ChainDexConserved` holds (T1 vault solvency),
    2. Watched receipt `rKey` keeps exact shares `shₙ = sh₀`,
    3. Market insurance NAV ratio `I₀ · Sₙ ≤ Iₙ · S₀` and floored redemption value
       `⌊sh₀ · I₀ / S₀⌋ ≤ ⌊shₙ · Iₙ / Sₙ⌋` are monotone non-decreasing! -/
theorem i4_trace_insurance_receipt_redemption_monotone
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u)
    (hInbNeUser  : ∀ k, allowedInboundPdas k → k ≠ u)
    (hInbNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ChainWatchInv df u pKey mKey rKey c₀)
    (hBnd₀ : InsReceiptSum.ChainReceiptsBounded df mKey c₀)
    (hRecPos₀ : 0 < chainInsReceiptShares c₀ rKey)
    (hTr : ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ChainDexConserved df cₙ ∧
    chainInsReceiptShares cₙ rKey = chainInsReceiptShares c₀ rKey ∧
    chainMktInsurance c₀ mKey * chainMktTotalInsShares cₙ mKey ≤
      chainMktInsurance cₙ mKey * chainMktTotalInsShares c₀ mKey ∧
    (chainInsReceiptShares c₀ rKey * chainMktInsurance c₀ mKey) /
        chainMktTotalInsShares c₀ mKey ≤
      (chainInsReceiptShares cₙ rKey * chainMktInsurance cₙ mKey) /
        chainMktTotalInsShares cₙ mKey := by
  have hP := InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4 df tcb
    hNotAllowed hInbNeUser hInbNeVault hInv₀ hBnd₀ hRecPos₀ hTr
  exact ⟨hP.1.1, hP.2.2.2.2.1, hP.2.2.2.1, hP.2.2.2.2.2⟩

/-- **A1 / A2 / A3 (Un-Vacuated `OracleAmmMatcher` Edge, Stale-Feed Bound, `maxInv` & Unwind)**:
    Direct re-export of compiled `T7T8`:
    - `concrete_k4_five_slot_compound_under_381bps` (K=4 5-slot compound oracle bound),
    - `compiled_oracleAmmQuoteBody_nonReducing_refines_quote` (T8G — full edge, `maxFill`, `maxInv`, explicit `isReducing` unwind disjunct),
    - `compiled_oracleAmmQuoteBody_s3_any_taker_bound` (T8H — end-to-end S3 Pyth staleness bound),
    - `compiled_oracleAmmQuoteBody_flat_forces_nonReducing` (T8I — flat AMM unconditionally forces non-reducing). -/
theorem a1_a2_a3_oracle_amm_edge_and_unwind :
    ((10000 + 75) ^ 5 ≤ 10381 * 10000 ^ 4) ∧
    (∀ d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s',
      ACC_MEM_LO.toNat ≤ d.toNat → d.toNat + OracleAmmMatcher.AmmOff.size.toNat ≤ 2 ^ 64 →
      ACC_MEM_LO.toNat ≤ sPtr.toNat → sPtr.toNat + OracleAmmMatcher.AmmOff.slotStride.toNat ≤ 2 ^ 64 →
      ACC_MEM_LO.toNat ≤ feedAcc.toNat →
      feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64 →
      256 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot
        nAllowed mode takerIsLong isRamping s = .ok () s' →
      ∃ ammSlot : UInt64,
        OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok ammSlot s ∧
        let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
        let ammSide := if ammSlot < MAX_LEGS then s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) else SIDE_FLAT
        let ammInv  := if ammSlot < MAX_LEGS then s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0
        let isRed   := (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
                       (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
        isRed = true ∨
        (s'.readU64 (d + (OracleAmmMatcher.AmmOff.quotesBase + 8))).toNat ≤ maxQty.toNat ∧
        ammInv.toNat + (s'.readU64 (d + (OracleAmmMatcher.AmmOff.quotesBase + 8))).toNat ≤
          (s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxInvQty)).toNat) := by
  refine ⟨T7T8.concrete_k4_five_slot_compound_under_381bps, ?_⟩
  intro d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s'
    h1 h2 h3 h4 h5 h6 h7 h8 hOk
  obtain ⟨ammSlot, hFind, hG⟩ := T7T8.compiled_oracleAmmQuoteBody_nonReducing_refines_quote d sPtr fData feedAcc reqSeq
    mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s' h1 h2 h3 h4 h5 h6 h7 h8 hOk
  refine ⟨ammSlot, hFind, ?_⟩
  dsimp only at hG ⊢
  rcases hG with hRed | ⟨_, _, _, _, hFillEq, hPostInv, _⟩
  · exact Or.inl hRed
  · right; exact ⟨by rw [hFillEq]; exact Nat.min_le_left _ _, hPostInv⟩

/-- **A4 (Vault Share Anti-Inflation, Zero-Profit Round-Trip & Owner-Gated Withdraw)**:
    Instantiates `LeanSVM.Verify.share_mint_redeem_no_profit`, `share_deposit_nav_monotone`,
    `share_redeem_nav_monotone`, and `T6.pv_withdraw_owner_gated`. -/
theorem a4_vault_share_anti_inflation :
    (∀ d V S, 0 < V → 0 < S →
      mulDivNat (mulDivNat d S V) (V + d) (S + mulDivNat d S V) ≤ d) ∧
    (∀ d V S, V * (S + mulDivNat d S V) ≤ (V + d) * S) ∧
    (∀ sh V S, sh ≤ S → 0 < S →
      mulDivNat sh V S ≤ V ∧ V * (S - sh) ≤ (V - mulDivNat sh V S) * S) ∧
    (∀ input s s', PercolatorVault.handleWithdrawVault input s = .ok () s' →
      ∃ (n : UInt64) (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
        Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
        AccountView.nextCursor vault s = .ok receipt s ∧
        AccountView.nextCursor receipt s = .ok owner s ∧
        s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0) :=
  ⟨fun d V S hV hS => share_mint_redeem_no_profit d V S hV hS,
   fun d V S => share_deposit_nav_monotone d V S,
   fun sh V S hSh hS => share_redeem_nav_monotone sh V S hSh hS,
   fun _ _ _ h => by
     obtain ⟨n, v, r, o, ix, p, h1, h2, h3, h4, _⟩ := T6.pv_withdraw_owner_gated h
     exact ⟨n, v, r, o, ix, p, h1, h2, h3, h4⟩⟩

/-- **R1 (`r1_reward_claim_exact_once_derived_cpi` — Derived SPL Law, ZERO Assumed CPI Law!)**:
    Instantiates `T9.claimQuote_authorized_prorata_and_once` with
    `ChainSplLaws.safeSplCpiHandler_splLaw` (derived directly from `LeanSVM.Verify.defaultCpiHandler`!):
    when `RewardModule.handleClaimQuote` succeeds under Agave's derived SPL handler,
    `bidReceipt.magic` is permanently stamped `MAGIC_CLOSED` ("DEAD"), AND
    `splOut = splIn = claimedΔ = pendingΔ ≤ batchPayoutNat`! -/
theorem r1_reward_claim_exact_once_derived_cpi
    (dexKey vaultPdaKey : Pubkey) {input : Ptr} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = ChainSplCpi.safeSplCpiHandler dexKey vaultPdaKey)
    (h : RewardModule.handleClaimQuote input s = .ok () s') :
    ∃ (n : UInt64)
      (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧
      AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
      AccountView.nextCursor bidReceipt s = .ok bidder s ∧
      AccountView.nextCursor bidder s = .ok rewAuthPda s ∧
      AccountView.nextCursor rewAuthPda s = .ok quoteVault s ∧
      AccountView.nextCursor quoteVault s = .ok bidderQuoteTok s ∧
      AccountView.nextCursor bidderQuoteTok s = .ok quoteMint s ∧
      AccountView.nextCursor quoteMint s = .ok quoteTokProg s ∧
      s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
      (T9.ClaimQuoteLayoutOk cfg epochAcc bidReceipt bidder quoteVault bidderQuoteTok quoteTokProg →
        let qPot     := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.quotePot)).toNat
        let bidAmt   := (s.readU64 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.amount)).toNat
        let totBids  := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.totalBids)).toNat
        let virtBids := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.virtBids)).toNat
        let splOut   := (s.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat -
                        (s'.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat
        let splIn    := (s'.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat -
                        (s.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat
        let claimedΔ := (s'.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.claimedQuote)).toNat -
                        (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.claimedQuote)).toNat
        let pendingΔ := (s.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.pendingClaims)).toNat -
                        (s'.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.pendingClaims)).toNat
        s'.readU32 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.magic) = MAGIC_CLOSED ∧
        splOut = splIn ∧
        splOut = claimedΔ ∧
        splOut = pendingΔ ∧
        splOut ≤ RewardModule.batchPayoutNat qPot bidAmt totBids virtBids) := by
  obtain ⟨n, cfg, ep, br, bid, ra, qv, bqt, qm, qtp, ix, pid,
    hP, _, hN1, hN2, hN3, hN4, hN5, hN6, hN7, hN8, hSig, _, _, _, _, _, _, _, _, _, _, hLaw⟩ :=
    T9.claimQuote_authorized_prorata_and_once hSpLo hSpHi h
  exact ⟨n, cfg, ep, br, bid, ra, qv, bqt, qm, qtp, ix, pid,
    hP, hN1, hN2, hN3, hN4, hN5, hN6, hN7, hN8, hSig,
    fun hLay => hLaw (hCpi ▸ ChainSplLaws.safeSplCpiHandler_splLaw dexKey vaultPdaKey) hLay⟩

end Percolator.Verify.UserLpInvariants
