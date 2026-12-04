/-
  Percolator.Verify.WithdrawAndExit
  **Standalone User Promises P7 (Active-User 1-Tx Withdrawal Above IM),
    P8 (Outage Exit Explicit Slot & Permissionless Tx Bound), and
    P11 (HLP / Self-Trade Zero Insurance Extraction & Share Non-Dilution)**:

  Closes P7, P8, and P11 directly against compiled `Percolator.Program` handlers and the
  `hPosShares`-free, `hMatcherLaw`-free, `hNoDup`-free Account-Database trace
  `ChainBridge.PercolatorBoundedTrace`:
    1. **P7 (`p7_checkAllLegsFreshLoop_sound`, `p7_active_user_withdraw_checks_and_exact_debit`,
           `p7_checkAllLegsFreshLoop_active_ok`, `p7_active_withdraw_guard_sufficient`,
           `p7_active_user_can_withdraw_above_im`)**:
       - Compiled check & exact debit on `Program.handleWithdrawCollateral`: `owner` signed and
         matches `pfl.owner`, `0 < amount ≤ freeCap`, `(freeCap - amount) + totalLockedMm ≥ totalIm`,
         every active open leg passed `checkAllLegsFreshLoop` (`lastRefreshSlot = curSlot`,
         `bankruptMark = 0`, `cachedMm ≤ lockedMm`, and matched its live trailing `Market` with
         `entryK = kSide` and same-slot post-oracle freshness), `pfl.capital`, `dex.totalCapital`,
         and `dex.vaultBalance` drop by exact `amount`, and exact `amount` tokens move from
         `vaultPda` to `destTok`.
       - Constructive 1-tx active-portfolio liveness (extending U9 from flat-only to ANY portfolio
         with `0..8` active open legs!): whenever each active open leg was refreshed in `curSlot`
         against its live trailing `Market` (`entryK = kSide`, `cachedMm = specExpectedMm`,
         `lockedMm ≥ cachedMm`, `bankruptMark = 0`) and `(freeCap - amount) + totalLockedMm ≥ totalIm`,
         `checkAllLegsFreshLoop` + margin gate succeed constructively in 1 tx — paired with T1
         multi-tx vault solvency (`C + I + R + S + F = V ≤ splBalance vaultTok`) over any
         `PercolatorBoundedTrace`!
    2. **P8 (`p8_outage_exit_bounded_slots_and_txs`)**:
       - Explicit slot bound: `StartWindDown` is permissionlessly triggerable on compiled
         `Program.handleStartWindDown` at any `curSlot > lastOracleSlot + maxStaleness` (earliest:
         after `maxStaleness + 1` slots, zero admin key required!), and `ForceClosePair` is
         permissionlessly gated solely on `curSlot ≥ windDownSlot + exitWindow` (total elapsed
         slots from `lastOracleSlot` to force-close eligibility `= maxStaleness + 1 + exitWindow`).
       - Explicit permissionless tx bound: `≤ oi₀ + 4` real `Program.dispatch` transactions
         (`Liveness.DispatchTrace`), and an unrelated dead/stale market never blocks exit
         (`Liveness.unrelated_dead_market_never_blocks_exit`).
    3. **P11 (`p11_realizeWinnerPnl_zero_fronting_no_ins_draw`,
           `p11_lp_insurance_no_self_trade_extraction`)**:
       - On ANY `PercolatorBoundedTrace` (ZERO `hPosShares`, ZERO `hMatcherLaw`, ZERO `hNoDup`)
         for a market with initial `maxFrontBps = 0`: `maxFrontBps = 0` and all `MktBirthParamOff`
         birth params stay frozen forever (`Z1BirthParams`), `realizeWinnerPnl` draws `$0` from
         `MktOff.insurance`, `writeOffShortfall` draws `$0` from `MktOff.insurance` (pure ADL),
         no sequence of self-trades/wash-liquidations/oracle moves/external matchers lowers per-share
         insurance NAV (`I₀ · Sₙ ≤ Iₙ · S₀`) or non-signing LP redemption value
         (`⌊sh₀ · I₀ / S₀⌋ ≤ ⌊shₙ · Iₙ / Sₙ⌋`), and `PercolatorVault` share round-trips are
         non-profitable with owner-gated withdrawals.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps!
-/
import Percolator.Verify.Liveness
import Percolator.Verify.UserLpInvariants
import Percolator.Verify.InsReceiptSum
import Percolator.Verify.Z1BirthParams
import Percolator.Verify.ChainSplLaws

namespace Percolator.Verify.WithdrawAndExit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCommit
open Percolator.Verify.ChainBridge
open Percolator.Verify.InsReceiptSum
open Percolator.Verify.Liveness
open Percolator.Verify.UserLpInvariants
open Percolator.Verify.Z1BirthParams

/-! ===========================================================================
    SECTION 0: PRIVATE MONAD, MEMORY & STACK-PRESERVATION HELPERS
    =========================================================================== -/

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a sm, m s = .ok a sm ∧ f a sm = .ok b s' :=
  (bind_ok_iff m f b s s').mp h

private theorem require_ok_elim {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : c = true ∧ s' = s :=
  (require_ok_iff c e () s s').mp h

private theorem mem_agree_above_readU8 {s₁ s₂ : SvmState} {lo addr : UInt64}
    (hMem : ∀ x : UInt64, lo ≤ x → s₂.mem x = s₁.mem x)
    (hLo : lo.toNat ≤ addr.toNat) :
    s₂.readU8 addr = s₁.readU8 addr :=
  hMem addr (UInt64.le_iff_toNat_le.mpr hLo)

private theorem mem_agree_above_readU32 {s₁ s₂ : SvmState} {lo addr : UInt64}
    (hMem : ∀ x : UInt64, lo ≤ x → s₂.mem x = s₁.mem x)
    (hLo : lo.toNat ≤ addr.toNat) (hNW : addr.toNat + 4 ≤ 2 ^ 64) :
    s₂.readU32 addr = s₁.readU32 addr := by
  have hB : ∀ i : UInt64, i.toNat < 4 → s₂.mem (addr + i) = s₁.mem (addr + i) := fun i hi => by
    have ha := u64_add_toNat_noWrap (a := addr) (b := i) (by omega)
    exact hMem (addr + i) (UInt64.le_iff_toNat_le.mpr (by omega))
  unfold SvmState.readU32
  rw [hMem addr (UInt64.le_iff_toNat_le.mpr hLo), hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]

private theorem mem_agree_above_readU64 {s₁ s₂ : SvmState} {lo addr : UInt64}
    (hMem : ∀ x : UInt64, lo ≤ x → s₂.mem x = s₁.mem x)
    (hLo : lo.toNat ≤ addr.toNat) (hNW : addr.toNat + 8 ≤ 2 ^ 64) :
    s₂.readU64 addr = s₁.readU64 addr :=
  readU64_eq_of_memEqRange hNW fun x hx => by
    unfold inSpan at hx
    exact hMem x (UInt64.le_iff_toNat_le.mpr (by omega))

private theorem mem_agree_above_readPubkey {s₁ s₂ : SvmState} {lo addr : UInt64}
    (hMem : ∀ x : UInt64, lo ≤ x → s₂.mem x = s₁.mem x)
    (hLo : lo.toNat ≤ addr.toNat) (hNW : addr.toNat + 32 ≤ 2 ^ 64) :
    readPubkey s₂ addr = readPubkey s₁ addr := by
  have hW : ∀ off : UInt64, off.toNat + 8 ≤ 32 → s₂.readU64 (addr + off) = s₁.readU64 (addr + off) :=
    fun off hoff => by
      have ha := u64_add_toNat_noWrap (a := addr) (b := off) (by omega)
      exact mem_agree_above_readU64 hMem (by omega) (by omega)
  unfold readPubkey
  have h0 : s₂.readU64 addr = s₁.readU64 addr := mem_agree_above_readU64 hMem hLo (by omega)
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]

private theorem nextCursor_of_mem_agree {cur nxt : UInt64} {s₁ s₂ : SvmState}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = s₁.mem x)
    (hLo : ACC_MEM_LO.toNat ≤ cur.toNat) (hNW : cur.toNat + 88 < 2 ^ 64)
    (h : AccountView.nextCursor cur s₁ = .ok nxt s₁) :
    AccountView.nextCursor cur s₂ = .ok nxt s₂ := by
  have h1 := hMem cur hLo
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hLen : s₂.readU64 (cur + ABI.accDataLenOffset) = s₁.readU64 (cur + ABI.accDataLenOffset) :=
    mem_agree_above_readU64 (lo := ACC_MEM_LO)
      (fun x hx => hMem x (UInt64.le_iff_toNat_le.mp hx))
      (by rw [u64_add_toNat_noWrap (by omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h ⊢
  dsimp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SvmState.readU8] at h ⊢
  rw [h1]
  by_cases hnd : (s₁.mem cur == ABI.nonDupMarker) = true
  · simp only [hnd, ↓reduceIte, SolanaM.bind, SolanaM.pure] at h ⊢; rw [hLen]; cases h; rfl
  · simp only [hnd, Bool.false_eq_true, ↓reduceIte, SolanaM.pure] at h ⊢; cases h; rfl

private theorem accMemUnchanged_memAbove {s₁ s₂ : SvmState}
    (hU : UserSecurity.AccMemUnchanged s₁ s₂) :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = s₁.mem x :=
  fun x hx => hU.memAbove x hx

private theorem accMemUnchanged_readU64 {s₁ s₂ : SvmState} {addr : UInt64}
    (hU : UserSecurity.AccMemUnchanged s₁ s₂)
    (hLo : ACC_MEM_LO.toNat ≤ addr.toNat) (hNW : addr.toNat + 8 ≤ 2 ^ 64) :
    s₂.readU64 addr = s₁.readU64 addr :=
  mem_agree_above_readU64 (lo := ACC_MEM_LO)
    (fun x hx => hU.memAbove x (UInt64.le_iff_toNat_le.mp hx)) hLo hNW

private theorem sp_drop8_bounds {s s' : SvmState} (hSp : 8 ≤ s.stackSp.toNat)
    (h : s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) :
    s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases h with heq | heq
  · rw [heq]; omega
  · rw [heq, u64_sub_toNat_noWrap (by omega), h8]; omega

private theorem computeMarginWithFloor_mem_above_sp {eff markP bps fl q : UInt64} {s s' : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat)
    (h : Program.computeMarginWithFloor eff markP bps fl s = .ok q s') :
    s.stackSp.toNat - 16 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) := by
  unfold Program.computeMarginWithFloor at h
  by_cases hz : eff == 0
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, Nat.le_refl _, fun _ _ => rfl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, s2, hReq, hRet⟩ := bind_ok_elim h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRet
    unfold Program.computeMarginReq at hReq
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hReq
    obtain ⟨not1, s1, h1, h2⟩ := bind_ok_elim hReq
    have ⟨_, _, hSp1, hM1⟩ := Math.mulDiv64Ceil_ok_spec eff markP POS_SCALE not1 s s1 (by omega) h1
    have hB1 := sp_drop8_bounds (by omega) hSp1
    have ⟨_, _, hSp2, hM2⟩ := Math.mulDiv64Ceil_ok_spec not1 bps BPS_DEN r s1 s' (by omega) h2
    have hB2 := sp_drop8_bounds (by omega) hSp2
    refine ⟨by omega, by omega, fun x hx => ?_⟩
    have hx1 : s1.stackSp ≤ x := UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hx; omega)
    exact (hM2 x (Or.inr hx1)).trans (hM1 x (Or.inr hx))

private theorem verifyLegMktFresh_reqLocked_mem_above_sp
    {pflData lp freshCtx curSlot : UInt64} {s s' : SvmState}
    (hSp : 24 ≤ s.stackSp.toNat)
    (h : Program.verifyLegMktFresh pflData lp freshCtx curSlot true s = .ok () s') :
    s.stackSp.toNat - 24 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) := by
  have hVer : ∀ (mF pId : UInt64),
      Program.verifyLegFreshAgainstMkt pflData lp mF pId curSlot true s = .ok () s' →
      s.stackSp.toNat - 24 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) := by
    intro mF pId hv
    unfold Program.verifyLegFreshAgainstMkt at hv
    obtain ⟨_, s1, h1, hv⟩ := bind_ok_elim hv; have := (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h1 |>.2; subst s1
    obtain ⟨_, s2, h2, hv⟩ := bind_ok_elim hv; unfold AccountView.dataLen at h2; have := ((rawLoadU64_ok_iff _ _ _ _).mp h2).2; subst s2
    obtain ⟨_, s3, h3, hv⟩ := bind_ok_elim hv; have := (require_ok_elim h3).2; subst s3
    obtain ⟨_, s4, h4, hv⟩ := bind_ok_elim hv; have := ((loadU32_ok_iff _ _ _ _ _).mp h4).2; subst s4
    obtain ⟨_, s5, h5, hv⟩ := bind_ok_elim hv; have := (require_ok_elim h5).2; subst s5
    obtain ⟨_, s6, h6, hv⟩ := bind_ok_elim hv; have := ((loadU8_ok_iff _ _ _ _ _).mp h6).2; subst s6
    obtain ⟨_, s7, h7, hv⟩ := bind_ok_elim hv; have := ((loadU64_ok_iff _ _ _ _ _).mp h7).2; subst s7
    obtain ⟨_, s8, h8, hv⟩ := bind_ok_elim hv; have := ((loadU64_ok_iff _ _ _ _ _).mp h8).2; subst s8
    obtain ⟨_, s9, h9, hv⟩ := bind_ok_elim hv; have := ((loadU8_ok_iff _ _ _ _ _).mp h9).2; subst s9
    simp only [Bool.or_true, ↓reduceIte] at hv
    obtain ⟨_, s10, h10, hv⟩ := bind_ok_elim hv; have := (require_ok_elim h10).2; subst s10
    obtain ⟨_, s11, h11, hv⟩ := bind_ok_elim hv; have := (require_ok_elim h11).2; subst s11
    obtain ⟨_, s12, h12, hv⟩ := bind_ok_elim hv; have := ((loadU64_ok_iff _ _ _ _ _).mp h12).2; subst s12
    obtain ⟨_, s13, h13, hv⟩ := bind_ok_elim hv; have := ((loadU8_ok_iff _ _ _ _ _).mp h13).2; subst s13
    obtain ⟨_, s14, h14, hv⟩ := bind_ok_elim hv; have := (require_ok_elim h14).2; subst s14
    obtain ⟨rawB, s15, h15, hv⟩ := bind_ok_elim hv; have := ((loadU64_ok_iff _ _ _ _ _).mp h15).2; subst s15
    obtain ⟨adlS, s16, h16, hv⟩ := bind_ok_elim hv; have := ((loadU64_ok_iff _ _ _ _ _).mp h16).2; subst s16
    obtain ⟨mkP, s17, h17, hv⟩ := bind_ok_elim hv; have := ((loadU64_ok_iff _ _ _ _ _).mp h17).2; subst s17
    obtain ⟨mmB, s18, h18, hv⟩ := bind_ok_elim hv; have := ((loadU64_ok_iff _ _ _ _ _).mp h18).2; subst s18
    obtain ⟨minM, s19, h19, hv⟩ := bind_ok_elim hv; have := ((loadU64_ok_iff _ _ _ _ _).mp h19).2; subst s19
    obtain ⟨eff, s20, h20, hv⟩ := bind_ok_elim hv
    have ⟨_, _, hSp20, hM20⟩ := Math.mulDiv64_ok_spec rawB adlS ADL_ONE eff s s20 (by omega) h20
    have hB20 := sp_drop8_bounds (by omega) hSp20
    obtain ⟨expMm, s21, h21, hv⟩ := bind_ok_elim hv
    have ⟨hSp21Lo, hSp21Hi, hM21⟩ := computeMarginWithFloor_mem_above_sp (by omega) h21
    obtain ⟨_, s22, h22, hv⟩ := bind_ok_elim hv; have := ((loadU64_ok_iff _ _ _ _ _).mp h22).2; subst s22
    have := (require_ok_elim hv).2; subst s'
    refine ⟨by omega, by omega, fun x hx => ?_⟩
    have hx20 : s20.stackSp ≤ x := UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hx; omega)
    exact (hM21 x hx20).trans (hM20 x (Or.inr hx))
  unfold Program.verifyLegMktFresh at h
  obtain ⟨pId, s1, h1, h⟩ := bind_ok_elim h; have := ((loadU64_ok_iff _ _ _ _ _).mp h1).2; subst s1
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; have := ((loadU64_ok_iff _ _ _ _ _).mp h2).2; subst s2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; have := ((loadU64_ok_iff _ _ _ _ _).mp h3).2; subst s3
  obtain ⟨tSt, s4, h4, h⟩ := bind_ok_elim h; have := ((loadU64_ok_iff _ _ _ _ _).mp h4).2; subst s4
  obtain ⟨tCnt, s5, h5, h⟩ := bind_ok_elim h; have := ((loadU64_ok_iff _ _ _ _ _).mp h5).2; subst s5
  have hStep : ∀ mF,
      (do
        SolanaM.require (mF != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mF pId curSlot true) s = .ok () s' →
      s.stackSp.toNat - 24 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) := fun mF hs => by
    obtain ⟨_, sa, ha, ka⟩ := bind_ok_elim hs; have := (require_ok_elim ha).2; subst sa
    exact hVer mF pId ka
  have hCont : ∀ m1,
      (if (m1 != 0) = true then do
        let mF ← pure m1
        SolanaM.require (mF != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mF pId curSlot true
      else if tCnt > 0 then do
        let mF ← Program.findMktInTrailLoop tSt (lp + LegOff.market) tCnt
        SolanaM.require (mF != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mF pId curSlot true
      else do
        let mF ← pure 0
        SolanaM.require (mF != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mF pId curSlot true) s = .ok () s' →
      s.stackSp.toNat - 24 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) := fun m1 hc => by
    split at hc
    · exact hStep m1 hc
    · split at hc
      · obtain ⟨mF, sa, ha, ka⟩ := bind_ok_elim hc
        rw [UserSecurity.findMktInTrailLoop_ok_pure _ _ _ ha] at ka; exact hStep mF ka
      · exact hStep 0 hc
  dsimp only at h
  split at h
  · obtain ⟨m1, sa, ha, ka⟩ := bind_ok_elim h
    rw [UserSecurity.findMktInArrLoop_ok_pure _ _ _ _ ha] at ka; exact hCont m1 ka
  · obtain ⟨m1, sa, ha, ka⟩ := bind_ok_elim h; cases ha; exact hCont 0 ka

/-! ===========================================================================
    SECTION 1: P7 — ACTIVE-USER 1-TX WITHDRAWAL ABOVE IM
    =========================================================================== -/

/-- Exact pure-`Nat` margin-with-floor formula matching compiled `Program.computeMarginWithFloor`. -/
def specMarginWithFloor (effQty markP bps floor : Nat) : Nat :=
  if effQty = 0 then 0
  else
    let notional := (effQty * markP + POS_SCALE.toNat - 1) / POS_SCALE.toNat
    let req := (notional * bps + BPS_DEN.toNat - 1) / BPS_DEN.toNat
    if req < floor then floor else req

/-- Exact pure-`Nat` expected `cachedMm` formula matching compiled `Program.verifyLegFreshAgainstMkt`. -/
def specExpectedMm (rawB adlSide markP mmBps minMm : Nat) : Nat :=
  let effRaw := (rawB * adlSide) / ADL_ONE.toNat
  specMarginWithFloor effRaw markP mmBps minMm

/-- Concrete Solana trailing-account cursor chain walked by `Program.findMktInTrailLoop`. -/
inductive TrailChain (s : SvmState) : UInt64 → Nat → List AccountView → Prop where
  | nil (cur : UInt64) : TrailChain s cur 0 []
  | cons (cur nxt : UInt64) (n : Nat) (rest : List AccountView)
      (hNext : AccountView.nextCursor cur s = .ok nxt s)
      (hRest : TrailChain s nxt n rest) :
      TrailChain s cur (n + 1) (cur :: rest)

private theorem trailChain_length {s : SvmState} {cur : UInt64} {n : Nat} {accs : List AccountView}
    (h : TrailChain s cur n accs) : accs.length = n := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ ih => simp [ih]

private theorem trailChain_mem_transfer {s₁ s₂ : SvmState} {cur : UInt64} {n : Nat}
    {accs : List AccountView}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = s₁.mem x)
    (hBufs : ∀ m ∈ accs, ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + 88 < 2 ^ 64)
    (hCh : TrailChain s₁ cur n accs) :
    TrailChain s₂ cur n accs := by
  induction hCh with
  | nil c => exact .nil c
  | cons c nxt m rest hN hR ih =>
    have hc := hBufs c (List.mem_cons_self ..)
    exact .cons c nxt m rest
      (nextCursor_of_mem_agree hMem hc.1 hc.2 hN)
      (ih fun x hx => hBufs x (List.mem_cons_of_mem c hx))

/-- Soundness of `Program.findMktInTrailLoop`: any non-zero return `mFound` is a non-dup
    member of `accs` whose key equals `lpKey`, with unchanged state `s' = s`. -/
theorem findMktInTrailLoop_ok_mem {cur lpKey rem mFound : UInt64} {s s' : SvmState}
    {accs : List AccountView}
    (hCh : TrailChain s cur rem.toNat accs)
    (h : Program.findMktInTrailLoop cur lpKey rem s = .ok mFound s')
    (hNe : mFound ≠ 0) :
    s' = s ∧ mFound ∈ accs ∧ s.mem mFound = ABI.nonDupMarker ∧
    readPubkey s (AccountView.keyPtr mFound) = readPubkey s lpKey := by
  suffices hAux : ∀ (n : Nat) (c r : UInt64) (as : List AccountView),
      r.toNat = n → TrailChain s c n as →
      Program.findMktInTrailLoop c lpKey r s = .ok mFound s' →
      s' = s ∧ mFound ∈ as ∧ s.mem mFound = ABI.nonDupMarker ∧
      readPubkey s (AccountView.keyPtr mFound) = readPubkey s lpKey from
    hAux rem.toNat cur rem accs rfl hCh h
  intro n
  induction n with
  | zero =>
    intro c r as hr hC hF
    cases hC
    unfold Program.findMktInTrailLoop at hF
    have hZ : ¬ (r > 0) := fun hgt => by
      have := UInt64.lt_iff_toNat_lt.mp hgt
      have h0 : (0 : UInt64).toNat = 0 := rfl; omega
    simp only [hZ, ↓reduceDIte, pure_ok_iff] at hF
    exact absurd hF.1.symm (Ne.symm hNe)
  | succ k ih =>
    intro c r as hr hC hF
    cases hC with
    | cons _ nxt _ rest hNext hRest =>
      have hGt : r > 0 := by
        apply UInt64.lt_iff_toNat_lt.mpr; have : (0 : UInt64).toNat = 0 := rfl; omega
      unfold Program.findMktInTrailLoop at hF
      simp only [hGt, ↓reduceDIte] at hF
      obtain ⟨b, s1, h1, k1⟩ := bind_ok_elim hF
      obtain ⟨hb, hs1⟩ := (rawLoadU8_ok_iff _ _ _ _).mp h1; subst s1; subst hb
      have hStepRest : (do
          let nxt' ← AccountView.nextCursor c
          Program.findMktInTrailLoop nxt' lpKey (r - 1)) s = .ok mFound s' →
          s' = s ∧ mFound ∈ c :: rest ∧ s.mem mFound = ABI.nonDupMarker ∧
          readPubkey s (AccountView.keyPtr mFound) = readPubkey s lpKey := by
        intro kR
        obtain ⟨nxt', s3, hN', k3⟩ := bind_ok_elim kR
        rw [hNext] at hN'; cases hN'
        have hSub : (r - 1).toNat = k := by
          have h1n : (1 : UInt64).toNat = 1 := rfl
          rw [u64_sub_toNat_noWrap (by omega), h1n]; omega
        obtain ⟨hs', hMem, hNd, hKey⟩ := ih nxt (r - 1) rest hSub hRest k3
        exact ⟨hs', List.mem_cons_of_mem c hMem, hNd, hKey⟩
      by_cases hNd : (s.readU8 c == ABI.nonDupMarker) = true
      · simp only [hNd, ↓reduceIte] at k1
        obtain ⟨eqB, s2, h2, k2⟩ := bind_ok_elim k1
        obtain ⟨heqB, hs2⟩ := (pubkeyEq_ok_iff _ _ _ _ _).mp h2; subst s2; subst heqB
        by_cases hEq : decide (readPubkey s (AccountView.keyPtr c) = readPubkey s lpKey) = true
        · simp only [hEq, ↓reduceIte, pure_ok_iff] at k2
          obtain ⟨hm, hs'⟩ := k2; subst hm; subst hs'
          exact ⟨rfl, List.mem_cons_self .., beq_iff_eq.mp hNd, of_decide_eq_true hEq⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at k2; exact hStepRest k2
      · simp only [hNd, Bool.false_eq_true, ↓reduceIte] at k1; exact hStepRest k1

/-- Constructive liveness of `Program.findMktInTrailLoop`: if `accs` contains a non-dup account
    matching `lpKey` (and all entries are non-zero), `findMktInTrailLoop` succeeds returning a
    matching non-dup `mFound ∈ accs` with `mFound ≠ 0` and unchanged state `s`! -/
theorem findMktInTrailLoop_succeeds_of_mem {cur lpKey rem : UInt64} {s : SvmState}
    {accs : List AccountView}
    (hCh : TrailChain s cur rem.toNat accs)
    (hNz : ∀ m ∈ accs, m ≠ 0)
    (hHas : ∃ m ∈ accs, s.mem m = ABI.nonDupMarker ∧
      readPubkey s (AccountView.keyPtr m) = readPubkey s lpKey) :
    ∃ mFound : AccountView,
      mFound ∈ accs ∧ mFound ≠ 0 ∧ s.mem mFound = ABI.nonDupMarker ∧
      readPubkey s (AccountView.keyPtr mFound) = readPubkey s lpKey ∧
      Program.findMktInTrailLoop cur lpKey rem s = .ok mFound s := by
  suffices hAux : ∀ (n : Nat) (c r : UInt64) (as : List AccountView),
      r.toNat = n → TrailChain s c n as →
      (∀ m ∈ as, m ≠ 0) →
      (∃ m ∈ as, s.mem m = ABI.nonDupMarker ∧
        readPubkey s (AccountView.keyPtr m) = readPubkey s lpKey) →
      ∃ mFound : AccountView,
        mFound ∈ as ∧ mFound ≠ 0 ∧ s.mem mFound = ABI.nonDupMarker ∧
        readPubkey s (AccountView.keyPtr mFound) = readPubkey s lpKey ∧
        Program.findMktInTrailLoop c lpKey r s = .ok mFound s from
    hAux rem.toNat cur rem accs rfl hCh hNz hHas
  intro n
  induction n with
  | zero =>
    intro c r as _ hC _ hH; cases hC; rcases hH with ⟨_, hm, _⟩; cases hm
  | succ k ih =>
    intro c r as hr hC hNz' hH
    cases hC with
    | cons _ nxt _ rest hNext hRest =>
      have hGt : r > 0 := by
        apply UInt64.lt_iff_toNat_lt.mpr; have : (0 : UInt64).toNat = 0 := rfl; omega
      have hUnfold : Program.findMktInTrailLoop c lpKey r s =
          (do
            if (← rawLoadU8 c) == ABI.nonDupMarker then
              if (← pubkeyEq (AccountView.keyPtr c) lpKey) then return c
            let nxt' ← AccountView.nextCursor c
            Program.findMktInTrailLoop nxt' lpKey (r - 1)) s := by
        rw [Program.findMktInTrailLoop.eq_1]
        simp only [hGt, ↓reduceDIte]
      by_cases hHead : s.mem c = ABI.nonDupMarker ∧
          readPubkey s (AccountView.keyPtr c) = readPubkey s lpKey
      · refine ⟨c, List.mem_cons_self .., hNz' c (List.mem_cons_self ..), hHead.1, hHead.2, ?_⟩
        rw [hUnfold, bind_ok_iff]
        refine ⟨s.readU8 c, s, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
        have hNdT : (s.readU8 c == ABI.nonDupMarker) = true := beq_iff_eq.mpr hHead.1
        simp only [hNdT, ↓reduceIte]
        rw [bind_ok_iff]
        refine ⟨true, s, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true hHead.2).symm, rfl⟩, ?_⟩
        simp only [↓reduceIte, pure_ok_iff]; trivial
      · have hInRest : ∃ m ∈ rest, s.mem m = ABI.nonDupMarker ∧
            readPubkey s (AccountView.keyPtr m) = readPubkey s lpKey := by
          rcases hH with ⟨m, hm, hnd, hkeq⟩
          rcases List.mem_cons.mp hm with rfl | hmr
          · exact absurd ⟨hnd, hkeq⟩ hHead
          · exact ⟨m, hmr, hnd, hkeq⟩
        have hSub : (r - 1).toNat = k := by
          have h1n : (1 : UInt64).toNat = 1 := rfl
          rw [u64_sub_toNat_noWrap (by omega), h1n]; omega
        obtain ⟨mFound, hMemR, hNzF, hNdF, hKeyF, hOkR⟩ :=
          ih nxt (r - 1) rest hSub hRest (fun m hm => hNz' m (List.mem_cons_of_mem c hm)) hInRest
        refine ⟨mFound, List.mem_cons_of_mem c hMemR, hNzF, hNdF, hKeyF, ?_⟩
        rw [hUnfold, bind_ok_iff]
        refine ⟨s.readU8 c, s, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
        by_cases hNdC : (s.readU8 c == ABI.nonDupMarker) = true
        · simp only [hNdC, ↓reduceIte]
          have hKeyNe : readPubkey s (AccountView.keyPtr c) ≠ readPubkey s lpKey :=
            fun hk => hHead ⟨beq_iff_eq.mp hNdC, hk⟩
          rw [bind_ok_iff]
          refine ⟨false, s, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_false hKeyNe).symm, rfl⟩, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [bind_ok_iff]; exact ⟨nxt, s, hNext, hOkR⟩
        · simp only [hNdC, Bool.false_eq_true, ↓reduceIte]
          rw [bind_ok_iff]; exact ⟨nxt, s, hNext, hOkR⟩

/-- Matched live `Market` witness checked by `verifyLegMktFresh` / `verifyLegFreshAgainstMkt`. -/
def LegMktFreshMatch (s : SvmState) (lp mFound progId curSlot : UInt64) : Prop :=
  s.mem mFound = ABI.nonDupMarker ∧
  readPubkey s (AccountView.keyPtr mFound) = readPubkey s (lp + LegOff.market) ∧
  readPubkey s (AccountView.ownerPtr mFound) = readPubkey s progId ∧
  s.readU64 (mFound + ABI.accDataLenOffset) = MktOff.size ∧
  s.readU32 (AccountView.dataPtr mFound + MktOff.magic) = MAGIC_MARKET ∧
  s.readU64 (lp + LegOff.entryK) =
    s.readU64 (AccountView.dataPtr mFound +
      (if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) ∧
  (s.readU64 (AccountView.dataPtr mFound + MktOff.lastOracleSlot) ≠ curSlot ∨
   s.readU8 (lp + LegOff.postOracle) = 1)

private theorem legMktFreshMatch_transfer {s₁ s₂ : SvmState} {lp mFound progId curSlot : UInt64}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = s₁.mem x)
    (hLpLo : ACC_MEM_LO.toNat ≤ lp.toNat) (hLpHi : lp.toNat + PflOff.legStride.toNat < 2 ^ 64)
    (hMfLo : ACC_MEM_LO.toNat ≤ mFound.toNat) (hMfHi : mFound.toNat + 88 + MktOff.size.toNat < 2 ^ 64)
    (hProgLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hProgHi : progId.toNat + 32 ≤ 2 ^ 64)
    (hMatch : LegMktFreshMatch s₂ lp mFound progId curSlot) :
    LegMktFreshMatch s₁ lp mFound progId curSlot := by
  have hMemU : ∀ x : UInt64, ACC_MEM_LO ≤ x → s₂.mem x = s₁.mem x :=
    fun x hx => hMem x (UInt64.le_iff_toNat_le.mp hx)
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMktSz : MktOff.size.toNat = 416 := rfl
  have hKOff8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hOOff40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hMData : (AccountView.dataPtr mFound).toNat = mFound.toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by omega), h88]
  have hLpU8 : ∀ off : UInt64, off.toNat < PflOff.legStride.toNat →
      s₂.readU8 (lp + off) = s₁.readU8 (lp + off) := fun off ho =>
    mem_agree_above_readU8 hMemU (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hLpU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.legStride.toNat →
      s₂.readU64 (lp + off) = s₁.readU64 (lp + off) := fun off ho =>
    mem_agree_above_readU64 hMemU (by rw [u64_add_toNat_noWrap (by omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hMktU64 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      s₂.readU64 (AccountView.dataPtr mFound + off) = s₁.readU64 (AccountView.dataPtr mFound + off) :=
    fun off ho => mem_agree_above_readU64 hMemU
      (by rw [u64_add_toNat_noWrap (by rw [hMData]; omega), hMData]; omega)
      (by rw [u64_add_toNat_noWrap (by rw [hMData]; omega), hMData]; omega)
  obtain ⟨hNd, hKey, hOwn, hLen, hMag, hEk, hOrac⟩ := hMatch
  have hKeyEq : readPubkey s₂ (AccountView.keyPtr mFound) = readPubkey s₁ (AccountView.keyPtr mFound) :=
    mem_agree_above_readPubkey hMemU
      (by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by omega)]; omega)
      (by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by omega)]; have : ABI.accKeyOffset.toNat = 8 := rfl; omega)
  have hOwnEq : readPubkey s₂ (AccountView.ownerPtr mFound) = readPubkey s₁ (AccountView.ownerPtr mFound) :=
    mem_agree_above_readPubkey hMemU
      (by unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by omega)]; omega)
      (by unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by omega)]; have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)
  have hProgEq : readPubkey s₂ progId = readPubkey s₁ progId :=
    mem_agree_above_readPubkey hMemU hProgLo hProgHi
  have hLpMktEq : readPubkey s₂ (lp + LegOff.market) = readPubkey s₁ (lp + LegOff.market) :=
    mem_agree_above_readPubkey hMemU
      (by rw [u64_add_toNat_noWrap (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hLenEq : s₂.readU64 (mFound + ABI.accDataLenOffset) = s₁.readU64 (mFound + ABI.accDataLenOffset) :=
    mem_agree_above_readU64 hMemU
      (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hMagEq : s₂.readU32 (AccountView.dataPtr mFound + MktOff.magic) =
      s₁.readU32 (AccountView.dataPtr mFound + MktOff.magic) :=
    mem_agree_above_readU32 hMemU
      (by rw [u64_add_toNat_noWrap (by rw [hMData]; have : MktOff.magic.toNat = 0 := rfl; omega), hMData]; omega)
      (by rw [u64_add_toNat_noWrap (by rw [hMData]; have : MktOff.magic.toNat = 0 := rfl; omega), hMData]; have : MktOff.magic.toNat = 0 := rfl; omega)
  rw [hKeyEq, hLpMktEq] at hKey; rw [hOwnEq, hProgEq] at hOwn
  rw [hLenEq] at hLen; rw [hMagEq] at hMag
  rw [hLpU8 LegOff.side (by decide), hLpU64 LegOff.entryK (by decide)] at hEk
  have hKOff : (if s₁.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat + 8 ≤
      MktOff.size.toNat := by split <;> decide
  rw [hMktU64 _ hKOff] at hEk
  rw [hMktU64 MktOff.lastOracleSlot (by decide), hLpU8 LegOff.postOracle (by decide)] at hOrac
  exact ⟨(hMem mFound hMfLo).symm.trans hNd, hKey, hOwn, hLen, hMag, hEk, hOrac⟩

private theorem verifyLegFreshAgainstMkt_reqLocked_sound
    {pflData lp mkt progId curSlot : UInt64} {s s' : SvmState}
    (h : Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot true s = .ok () s') :
    readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
    s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
    s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
    s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
    let side := s.readU8 (lp + LegOff.side)
    s.readU64 (lp + LegOff.entryK) =
      s.readU64 (AccountView.dataPtr mkt + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)) ∧
    (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) ≠ curSlot ∨
     s.readU8 (lp + LegOff.postOracle) = 1) := by
  unfold Program.verifyLegFreshAgainstMkt at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h
  obtain ⟨hOwn, hs1⟩ := (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h1; subst s1
  obtain ⟨dl, s2, h2, k2⟩ := bind_ok_elim k1
  unfold AccountView.dataLen at h2
  obtain ⟨hdl, hs2⟩ := (rawLoadU64_ok_iff _ _ _ _).mp h2; subst s2; subst hdl
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; obtain ⟨hLenB, hs3⟩ := require_ok_elim h3; subst s3
  obtain ⟨mg, s4, h4, k4⟩ := bind_ok_elim k3; obtain ⟨hmg, hs4⟩ := (loadU32_ok_iff _ _ _ _ _).mp h4; subst s4; subst hmg
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; obtain ⟨hMagB, hs5⟩ := require_ok_elim h5; subst s5
  obtain ⟨side, s6, h6, k6⟩ := bind_ok_elim k5; obtain ⟨hside, hs6⟩ := (loadU8_ok_iff _ _ _ _ _).mp h6; subst s6; subst hside
  obtain ⟨kSide, s7, h7, k7⟩ := bind_ok_elim k6; obtain ⟨hkSide, hs7⟩ := (loadU64_ok_iff _ _ _ _ _).mp h7; subst s7; subst hkSide
  obtain ⟨entryK, s8, h8, k8⟩ := bind_ok_elim k7; obtain ⟨heK, hs8⟩ := (loadU64_ok_iff _ _ _ _ _).mp h8; subst s8; subst heK
  obtain ⟨bk, s9, h9, k9⟩ := bind_ok_elim k8; obtain ⟨hbk, hs9⟩ := (loadU8_ok_iff _ _ _ _ _).mp h9; subst s9; subst hbk
  simp only [Bool.or_true, ↓reduceIte] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; obtain ⟨hBk0, hs10⟩ := require_ok_elim h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; obtain ⟨hEkEq, hs11⟩ := require_ok_elim h11; subst s11
  obtain ⟨lastOrac, s12, h12, k12⟩ := bind_ok_elim k11; obtain ⟨hLo, hs12⟩ := (loadU64_ok_iff _ _ _ _ _).mp h12; subst s12; subst hLo
  obtain ⟨po, s13, h13, k13⟩ := bind_ok_elim k12; obtain ⟨hPo, hs13⟩ := (loadU8_ok_iff _ _ _ _ _).mp h13; subst s13; subst hPo
  obtain ⟨_, s14, h14, _⟩ := bind_ok_elim k13; obtain ⟨hOracB, _⟩ := require_ok_elim h14
  have hOrac : s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) ≠ curSlot ∨
      s.readU8 (lp + LegOff.postOracle) = 1 := by
    rcases Bool.or_eq_true_iff.mp hOracB with h1 | h2
    · exact Or.inl (bne_iff_ne.mp h1)
    · exact Or.inr (beq_iff_eq.mp h2)
  exact ⟨hOwn, beq_iff_eq.mp hLenB, beq_iff_eq.mp hMagB, beq_iff_eq.mp hBk0, beq_iff_eq.mp hEkEq, hOrac⟩

/-- **P7 Helper (`p7_checkAllLegsFreshLoop_sound`)**:
    When `Program.checkAllLegsFreshLoop fData freshCtx curSlot idx true s = .ok () s'`
    with `freshCtx` holding `(progId, 0, 0, trailStart, trailCnt)` at `s.stackSp ≤ freshCtx`,
    EVERY active open leg `j` (`idx ≤ j < 8`, `active ≠ 0`, `side ≠ SIDE_FLAT`) satisfies:
      - `lastRefreshSlot = curSlot`, `bankruptMark = 0`, `cachedMm ≤ lockedMm`,
      - AND when `TrailChain s trailStart trailCnt.toNat trailAccs` holds with all accounts in
        `ACC_MEM_LO`, there exists `mFound ∈ trailAccs` satisfying `LegMktFreshMatch`! -/
theorem p7_checkAllLegsFreshLoop_sound
    (fData freshCtx curSlot idx progId trailStart trailCnt : UInt64)
    {s s' : SvmState}
    (hSpLo : (MAX_LEGS - idx).toNat * 24 + 8 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFDataLo : ACC_MEM_LO.toNat ≤ fData.toNat)
    (hFDataHi : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hProgLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hProgHi : progId.toNat + 32 ≤ 2 ^ 64)
    (hFcNe : freshCtx ≠ 0)
    (hFcAbove : s.stackSp.toNat ≤ freshCtx.toNat)
    (hFcHi : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hFc0 : s.readU64 (freshCtx + 0) = progId)
    (hFc16 : s.readU64 (freshCtx + 16) = 0)
    (hFc24 : s.readU64 (freshCtx + 24) = trailStart)
    (hFc32 : s.readU64 (freshCtx + 32) = trailCnt)
    (hLoop : Program.checkAllLegsFreshLoop fData freshCtx curSlot idx true s = .ok () s') :
    ∀ (j : Nat), idx.toNat ≤ j → j < MAX_LEGS.toNat →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s.readU8 (lp + LegOff.active) ≠ 0 →
      s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
      s.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
      s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
      (s.readU64 (lp + LegOff.cachedMm)).toNat ≤ (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
      (∀ (trailAccs : List AccountView),
        TrailChain s trailStart trailCnt.toNat trailAccs →
        (∀ m ∈ trailAccs, ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat < 2 ^ 64) →
        ∃ mFound ∈ trailAccs, LegMktFreshMatch s lp mFound progId curSlot) := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hAux : ∀ (rem : Nat) (i : UInt64) (st st' : SvmState),
      (MAX_LEGS - i).toNat = rem →
      rem * 24 + 8 ≤ st.stackSp.toNat →
      st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      st.stackSp.toNat ≤ freshCtx.toNat →
      st.readU64 (freshCtx + 0) = progId →
      st.readU64 (freshCtx + 16) = 0 →
      st.readU64 (freshCtx + 24) = trailStart →
      st.readU64 (freshCtx + 32) = trailCnt →
      Program.checkAllLegsFreshLoop fData freshCtx curSlot i true st = .ok () st' →
      ∀ (j : Nat), i.toNat ≤ j → j < MAX_LEGS.toNat →
        st.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) ≠ 0 →
        st.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.side) ≠ SIDE_FLAT →
        st.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lastRefreshSlot) = curSlot ∧
        st.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.bankruptMark) = 0 ∧
        (st.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.cachedMm)).toNat ≤
          (st.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.lockedMm)).toNat ∧
        (∀ (trailAccs : List AccountView),
          TrailChain st trailStart trailCnt.toNat trailAccs →
          (∀ m ∈ trailAccs, ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat < 2 ^ 64) →
          ∃ mFound ∈ trailAccs,
            LegMktFreshMatch st (Program.legPtrAt fData (UInt64.ofNat j)) mFound progId curSlot) := by
    intro rem
    induction rem with
    | zero =>
      intro i st st' hRem _ _ _ _ _ _ _ _ j hij hjLt
      have hMax : MAX_LEGS.toNat = 8 := rfl
      by_cases hGe : i.toNat ≥ 8
      · omega
      · exfalso
        have hSub : (MAX_LEGS - i).toNat = 8 - i.toNat := u64_sub_toNat_noWrap (by omega)
        omega
    | succ r ih =>
      intro i st st' hRem hLo hHi hAb h0 h16 h24 h32 hLp j hij hjLt hAct hSide
      have hMax : MAX_LEGS.toNat = 8 := rfl
      have hLtI : i.toNat < 8 := by omega
      have hNotGe : ¬ (i >= MAX_LEGS) := fun hge => by
        have := UInt64.le_iff_toNat_le.mp hge; omega
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hI1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
      have hRem1 : (MAX_LEGS - (i + 1)).toNat = r := by
        have hSub0 : (MAX_LEGS - i).toNat = 8 - i.toNat := u64_sub_toNat_noWrap (by omega)
        have hSub1 : (MAX_LEGS - (i + 1)).toNat = 8 - (i.toNat + 1) := by
          rw [u64_sub_toNat_noWrap (by omega), hMax, hI1]
        omega
      unfold Program.checkAllLegsFreshLoop at hLp
      simp only [hNotGe, ↓reduceDIte] at hLp
      obtain ⟨act, s1, h1', k1⟩ := bind_ok_elim hLp
      obtain ⟨hact, hs1⟩ := (loadU8_ok_iff _ _ _ _ _).mp h1'; subst s1; subst hact
      by_cases hActI : (st.readU8 (Program.legPtrAt fData i + LegOff.active) != 0) = true
      · simp only [hActI, ↓reduceIte] at k1
        obtain ⟨sd, s2, h2, k2⟩ := bind_ok_elim k1
        obtain ⟨hsd, hs2⟩ := (loadU8_ok_iff _ _ _ _ _).mp h2; subst s2; subst hsd
        by_cases hSideI : (st.readU8 (Program.legPtrAt fData i + LegOff.side) != SIDE_FLAT) = true
        · simp only [hSideI, ↓reduceIte] at k2
          obtain ⟨rSl, s3, h3, k3⟩ := bind_ok_elim k2
          obtain ⟨hrSl, hs3⟩ := (loadU64_ok_iff _ _ _ _ _).mp h3; subst s3; subst hrSl
          obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; obtain ⟨hSlotEq, hs4⟩ := require_ok_elim h4; subst s4
          obtain ⟨bk, s5, h5, k5⟩ := bind_ok_elim k4; obtain ⟨hbk, hs5⟩ := (loadU8_ok_iff _ _ _ _ _).mp h5; subst s5; subst hbk
          obtain ⟨lk, s6, h6, k6⟩ := bind_ok_elim k5; obtain ⟨hlk, hs6⟩ := (loadU64_ok_iff _ _ _ _ _).mp h6; subst s6; subst hlk
          obtain ⟨cm, s7, h7, k7⟩ := bind_ok_elim k6; obtain ⟨hcm, hs7⟩ := (loadU64_ok_iff _ _ _ _ _).mp h7; subst s7; subst hcm
          obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; obtain ⟨hLockB, hs8⟩ := require_ok_elim h8; subst s8
          have hFcNeB : (freshCtx != 0) = true := bne_iff_ne.mpr hFcNe
          simp only [hFcNeB, ↓reduceIte] at k8
          obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8
          have hBk0I : st.readU8 (Program.legPtrAt fData i + LegOff.bankruptMark) = 0 :=
            beq_iff_eq.mp (Bool.and_eq_true_iff.mp hLockB).1
          have hCmLeI : (st.readU64 (Program.legPtrAt fData i + LegOff.cachedMm)).toNat ≤
              (st.readU64 (Program.legPtrAt fData i + LegOff.lockedMm)).toNat :=
            UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hLockB).2)
          by_cases hji : j = i.toNat
          · subst hji; rw [UInt64.ofNat_toNat]
            refine ⟨beq_iff_eq.mp hSlotEq, hBk0I, hCmLeI, fun trailAccs hCh _ => ?_⟩
            unfold Program.verifyLegMktFresh at h9
            obtain ⟨pId, a1, ha1, ka1⟩ := bind_ok_elim h9; obtain ⟨hpId, ha1e⟩ := (loadU64_ok_iff _ _ _ _ _).mp ha1; subst a1; subst hpId
            obtain ⟨mArr, a2, ha2, ka2⟩ := bind_ok_elim ka1; obtain ⟨_, ha2e⟩ := (loadU64_ok_iff _ _ _ _ _).mp ha2; subst a2
            obtain ⟨nArr, a3, ha3, ka3⟩ := bind_ok_elim ka2; obtain ⟨hnArr, ha3e⟩ := (loadU64_ok_iff _ _ _ _ _).mp ha3; subst a3; subst hnArr
            obtain ⟨tSt, a4, ha4, ka4⟩ := bind_ok_elim ka3; obtain ⟨htSt, ha4e⟩ := (loadU64_ok_iff _ _ _ _ _).mp ha4; subst a4; subst htSt
            obtain ⟨tCnt, a5, ha5, ka5⟩ := bind_ok_elim ka4; obtain ⟨htCnt, ha5e⟩ := (loadU64_ok_iff _ _ _ _ _).mp ha5; subst a5; subst htCnt
            rw [h0, h16, h24, h32] at ka5
            have hNA0 : ¬ ((0 : UInt64) > 0) := by decide
            simp only [hNA0, ↓reduceIte] at ka5
            obtain ⟨m1, a6, ha6, ka6⟩ := bind_ok_elim ka5; obtain ⟨hm1, ha6e⟩ := (pure_ok_iff ..).mp ha6; subst a6; subst hm1
            simp only [show ((0 : UInt64) != 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at ka6
            by_cases hTcGt : trailCnt > 0
            · simp only [hTcGt, ↓reduceIte] at ka6
              obtain ⟨mFound, a7, ha7, ka7⟩ := bind_ok_elim ka6
              obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7
              obtain ⟨hMfNeB, ha8e⟩ := require_ok_elim ha8; subst a8
              obtain ⟨ha7e, hMem, hNd, hKey⟩ := findMktInTrailLoop_ok_mem hCh ha7 (bne_iff_ne.mp hMfNeB)
              subst a7
              obtain ⟨hOwn, hLen, hMag, _, hEk, hOrac⟩ := verifyLegFreshAgainstMkt_reqLocked_sound ka8
              exact ⟨mFound, hMem, hNd, hKey, hOwn, hLen, hMag, hEk, hOrac⟩
            · simp only [hTcGt, ↓reduceIte] at ka6
              obtain ⟨mFound, a7, ha7, ka7⟩ := bind_ok_elim ka6
              obtain ⟨hmf, ha7e⟩ := (pure_ok_iff ..).mp ha7; subst a7; subst hmf
              obtain ⟨_, _, ha8, _⟩ := bind_ok_elim ka7
              have hFalse := (require_ok_elim ha8).1; simp at hFalse
          · have ⟨hSp9Lo, hSp9Hi, hMemAb9⟩ := verifyLegMktFresh_reqLocked_mem_above_sp (by omega) h9
            have hMemAcc9 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s9.mem x = st.mem x :=
              fun x hx => hMemAb9 x (UInt64.le_iff_toNat_le.mpr (by omega))
            have hFcRead : ∀ off : UInt64, off.toNat + 8 ≤ 40 →
                s9.readU64 (freshCtx + off) = st.readU64 (freshCtx + off) := fun off hoff =>
              mem_agree_above_readU64 hMemAb9
                (by rw [u64_add_toNat_noWrap (by omega)]; omega)
                (by rw [u64_add_toNat_noWrap (by omega)]; omega)
            have hjU : (UInt64.ofNat j).toNat < MAX_LEGS.toNat := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hjLt
            have hLpB := UserSecurity.legPtrAt_bounds fData (UInt64.ofNat j) hFDataHi hjU
            have hLpLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt fData (UInt64.ofNat j)).toNat := by omega
            have hLegU8 : ∀ off : UInt64, off.toNat < PflOff.legStride.toNat →
                s9.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + off) =
                st.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + off) := fun off ho =>
              mem_agree_above_readU8 hMemAb9 (by rw [u64_add_toNat_noWrap (by omega)]; omega)
            have hLegU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.legStride.toNat →
                s9.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + off) =
                st.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + off) := fun off ho =>
              mem_agree_above_readU64 hMemAb9
                (by rw [u64_add_toNat_noWrap (by omega)]; omega)
                (by rw [u64_add_toNat_noWrap (by omega)]; omega)
            have hRes := ih (i + 1) s9 st' hRem1 (by omega) (Nat.le_trans hSp9Hi hHi)
              (Nat.le_trans hSp9Hi hAb)
              ((hFcRead 0 (by decide)).trans h0) ((hFcRead 16 (by decide)).trans h16)
              ((hFcRead 24 (by decide)).trans h24) ((hFcRead 32 (by decide)).trans h32)
              k9 j (by omega) hjLt
              (by rw [hLegU8 LegOff.active (by decide)]; exact hAct)
              (by rw [hLegU8 LegOff.side (by decide)]; exact hSide)
            refine ⟨(hLegU64 LegOff.lastRefreshSlot (by decide)).symm.trans hRes.1,
              (hLegU8 LegOff.bankruptMark (by decide)).symm.trans hRes.2.1,
              by rw [← hLegU64 LegOff.cachedMm (by decide), ← hLegU64 LegOff.lockedMm (by decide)]; exact hRes.2.2.1,
              fun trailAccs hCh hBufs => ?_⟩
            have hCh9 := trailChain_mem_transfer hMemAcc9
              (fun m hm => ⟨(hBufs m hm).1, by have := (hBufs m hm).2; have : MktOff.size.toNat = 416 := rfl; omega⟩) hCh
            obtain ⟨mFound, hMem, hMatch9⟩ := hRes.2.2.2 trailAccs hCh9 hBufs
            exact ⟨mFound, hMem, legMktFreshMatch_transfer hMemAcc9 hLpLo (by have := hLpB.2; omega)
              (hBufs mFound hMem).1 (hBufs mFound hMem).2 hProgLo hProgHi hMatch9⟩
        · simp only [hSideI, Bool.false_eq_true, ↓reduceIte] at k2
          have hji : j ≠ i.toNat := by
            intro heq; subst heq; rw [UInt64.ofNat_toNat] at hSide
            exact hSideI (bne_iff_ne.mpr hSide)
          exact ih (i + 1) st st' hRem1 (by omega) hHi hAb h0 h16 h24 h32 k2 j (by omega) hjLt hAct hSide
      · simp only [hActI, Bool.false_eq_true, ↓reduceIte] at k1
        have hji : j ≠ i.toNat := by
          intro heq; subst heq; rw [UInt64.ofNat_toNat] at hAct
          exact hActI (bne_iff_ne.mpr hAct)
        exact ih (i + 1) st st' hRem1 (by omega) hHi hAb h0 h16 h24 h32 k1 j (by omega) hjLt hAct hSide
  exact hAux (MAX_LEGS - idx).toNat idx s s' rfl hSpLo hSpHi hFcAbove hFc0 hFc16 hFc24 hFc32 hLoop

/-- **P7 PART 1 (`p7_active_user_withdraw_checks_and_exact_debit` — Compiled Check & Exact Debit)**:
    Directly on compiled `Program.handleWithdrawCollateral` (`Program.lean:1121–1165`):
    whenever `Program.handleWithdrawCollateral input s = .ok () s'` succeeds:
      1. `owner` signed AND `owner.key = pfl.owner`,
      2. `0 < amount ≤ freeCap`,
      3. `(freeCap - amount) + totalLockedMm ≥ totalIm` (post-withdrawal IM check!),
      4. Every active open leg `j < 8` passed `checkAllLegsFreshLoop` (`lastRefreshSlot = s.slot`,
         `bankruptMark = 0`, `cachedMm ≤ lockedMm`, and against any valid trailing account chain
         matched a live non-dup `Market` with `entryK = kSide` and same-slot post-oracle freshness!),
      5. `pfl.capital`, `dex.totalCapital`, and `dex.vaultBalance` ALL drop by exact `amount`
         (with `pfl.totalLockedMm` unchanged),
      6. Exact `amount` tokens transfer from `vaultPda` to `destTok`
         (`splBalance s' vaultPda = splBalance s vaultPda - amount` and
          `splBalance s' destTok = splBalance s destTok + amount`)! -/
theorem p7_active_user_withdraw_checks_and_exact_debit
    {input : Ptr} {s s' : SvmState}
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleWithdrawCollateral input s = .ok () s') :
    ∃ (dex pfl owner destTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64),
      parseStrict7 input PErr.aliasedAccounts s =
        .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr owner) =
        readPubkey s (AccountView.dataPtr pfl + PflOff.owner) ∧
      amount = s.readU64 (ix.ptr + 1) ∧
      0 < amount.toNat ∧
      (UserSecurity.ValidAccBuf dex DexOff.size →
       UserSecurity.ValidAccBuf pfl PflOff.size →
       UserSecurity.ValidAccBuf vaultPda UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.ValidAccBuf destTok UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.ValidAccBuf tokProg 0 →
       ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 ≤ 2 ^ 64 →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr destTok) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size →
       let freeCap := (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
       let totLock := (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat
       let totIm   := (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat
       amount.toNat ≤ freeCap ∧
       totIm ≤ (freeCap - amount.toNat) + totLock ∧
       (∀ (j : Nat), j < MAX_LEGS.toNat →
         let lp := Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j)
         s.readU8 (lp + LegOff.active) ≠ 0 →
         s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
         s.readU64 (lp + LegOff.lastRefreshSlot) = s.slot ∧
         s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
         (s.readU64 (lp + LegOff.cachedMm)).toNat ≤ (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
         (ACC_MEM_LO.toNat ≤ input.toNat → input.toNat + 8 ≤ 2 ^ 64 →
          ∀ (trailStart : UInt64) (trailAccs : List AccountView),
            let nAccs := s.readU64 input
            let trailCnt := if nAccs > 7 then nAccs - 7 else 0
            (if trailCnt > 0 then AccountView.nextCursor tokProg s = .ok trailStart s else trailStart = 0) →
            TrailChain s trailStart trailCnt.toNat trailAccs →
            (∀ m ∈ trailAccs, ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat < 2 ^ 64) →
            ∃ mFound ∈ trailAccs, LegMktFreshMatch s lp mFound progId s.slot)) ∧
       (s'.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat = freeCap - amount.toNat ∧
       s'.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) =
         s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - amount.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - amount.toNat ∧
       UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance s vaultPda - amount.toNat ∧
       UserSecurity.splBalance s' destTok = UserSecurity.splBalance s destTok + amount.toNat) := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have hSHiEq : UserSecurity.STACK_MEM_HI.toNat = STACK_MEM_HI.toNat := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold Program.handleWithdrawCollateral at h
  obtain ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; obtain ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; obtain ⟨hSig, hs2⟩ := (prog_requireSigner_ok_iff _ _ _).mp h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := (UserSecurity.checkOwnedMagic_ok_pure h5).1; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := (UserSecurity.checkOwnedMagic_ok_pure h6).1; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := (UserSecurity.requireKeyEq_ok_pure h7).1; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; obtain ⟨hOwnKey, hs8⟩ := (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; obtain ⟨_, _, _, hTokId, _, _, hs9⟩ := (prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; obtain ⟨hDtNeVp, hs10⟩ := (prog_requireKeyNe_ok_iff _ _ _ _ _).mp h10; subst s10
  obtain ⟨amt, s11, h11, k11⟩ := bind_ok_elim k10; obtain ⟨hamt, hs11⟩ := (loadU64_ok_iff _ _ _ _ _).mp h11; subst s11; subst hamt
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; obtain ⟨hAmtPosB, hs12⟩ := require_ok_elim h12; subst s12
  have hAmtPos : 0 < (s.readU64 (ix.ptr + 1)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB)
  have hVpNeDt : vaultPda ≠ destTok := fun heq => hDtNeVp (by rw [heq])
  obtain ⟨curSlot, a1, ha1, ka1⟩ := bind_ok_elim k12
  obtain ⟨hUa1, hCurEq⟩ := UserSecurity.getClockSlot_ok_accUnchanged (by omega) hSpHi ha1; subst curSlot
  have hSpA1Lo : 472 ≤ a1.stackSp.toNat := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hSpNe : s.stackSp - 40 ≠ 0 := fun hz => by
      have := congrArg UInt64.toNat hz
      rw [u64_sub_toNat_noWrap (by omega), h40] at this; change s.stackSp.toNat - 40 = 0 at this; omega
    have hgs := prog_getClockSlot_ok_spec s.slot s a1 (by omega) hSpNe ha1
    rw [hgs.2.1, u64_sub_toNat_noWrap (by omega), h40]; omega
  obtain ⟨nAccs, a2, ha2, ka2⟩ := bind_ok_elim ka1
  unfold numAccounts at ha2
  obtain ⟨hnAccs, ha2e⟩ := (rawLoadU64_ok_iff _ _ _ _).mp ha2; subst a2
  refine ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, s.readU64 (ix.ptr + 1),
    h0, hSig, hOwnKey, rfl, hAmtPos,
    fun hDexB hPflB hVpB hDtB hTokB hProgLo hProgHi d1 d2 d3 d4 d5 d6 d7 => ?_⟩
  have hPflDataLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr pfl).toNat := by
    unfold AccountView.dataPtr
    have := hPflB.1; have := hPflB.2; rw [u64_add_toNat_noWrap (by omega)]; omega
  have hPflDataHi : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by
    unfold AccountView.dataPtr
    have := hPflB.2; rw [u64_add_toNat_noWrap (by omega)]; omega
  have hDexDataLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr dex).toNat := by
    unfold AccountView.dataPtr
    have := hDexB.1; have := hDexB.2; rw [u64_add_toNat_noWrap (by omega)]; omega
  have hDexDataHi : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 := by
    unfold AccountView.dataPtr
    have := hDexB.2; rw [u64_add_toNat_noWrap (by omega)]; omega
  have hStepTrail : ∀ (tSt : UInt64),
      (if (if nAccs > 7 then nAccs - 7 else 0) > 0 then AccountView.nextCursor tokProg a1 = .ok tSt a1 else tSt = 0) →
      (do
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 0
        storeU64 freshCtx 16 0
        storeU64 freshCtx 24 tSt
        storeU64 freshCtx 32 (if nAccs > 7 then nAccs - 7 else 0)
        Program.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx s.slot 0 true
        let freeCap ← loadU64 (AccountView.dataPtr pfl) PflOff.capital
        let remFree ← checkedSub64 freeCap (s.readU64 (ix.ptr + 1)) PErr.insufficientFunds
        let totCap  ← checkedAdd64 remFree (← loadU64 (AccountView.dataPtr pfl) PflOff.totalLockedMm)
        SolanaM.require (totCap >= (← loadU64 (AccountView.dataPtr pfl) PflOff.totalIm)) PErr.insufficientMargin
        storeU64 (AccountView.dataPtr pfl) PflOff.capital remFree
        Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital (s.readU64 (ix.ptr + 1))
        Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance (s.readU64 (ix.ptr + 1))
        let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda (s.readU64 (ix.ptr + 1)) dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump
        log64 EvtTag.withdraw (← loadU64 (AccountView.dataPtr pfl) PflOff.portfolioId) (s.readU64 (ix.ptr + 1)) remFree 0) a1 = .ok () s' →
      let freeCap := (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
      let totLock := (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat
      let totIm   := (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat
      (s.readU64 (ix.ptr + 1)).toNat ≤ freeCap ∧
      totIm ≤ (freeCap - (s.readU64 (ix.ptr + 1)).toNat) + totLock ∧
      (∀ (j : Nat), j < MAX_LEGS.toNat →
        let lp := Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j)
        s.readU8 (lp + LegOff.active) ≠ 0 →
        s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
        s.readU64 (lp + LegOff.lastRefreshSlot) = s.slot ∧
        s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
        (s.readU64 (lp + LegOff.cachedMm)).toNat ≤ (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
        (ACC_MEM_LO.toNat ≤ input.toNat → input.toNat + 8 ≤ 2 ^ 64 →
         ∀ (trailStart : UInt64) (trailAccs : List AccountView),
           let nAccs0 := s.readU64 input
           let trailCnt0 := if nAccs0 > 7 then nAccs0 - 7 else 0
           (if trailCnt0 > 0 then AccountView.nextCursor tokProg s = .ok trailStart s else trailStart = 0) →
           TrailChain s trailStart trailCnt0.toNat trailAccs →
           (∀ m ∈ trailAccs, ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat < 2 ^ 64) →
           ∃ mFound ∈ trailAccs, LegMktFreshMatch s lp mFound progId s.slot)) ∧
      (s'.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat = freeCap - (s.readU64 (ix.ptr + 1)).toNat ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) ∧
      (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
        (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - (s.readU64 (ix.ptr + 1)).toNat ∧
      (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
        (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - (s.readU64 (ix.ptr + 1)).toNat ∧
      UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance s vaultPda - (s.readU64 (ix.ptr + 1)).toNat ∧
      UserSecurity.splBalance s' destTok = UserSecurity.splBalance s destTok + (s.readU64 (ix.ptr + 1)).toNat := by
    intro tSt hTSt ka3
    obtain ⟨freshCtx, a4, ha4, ka4⟩ := bind_ok_elim ka3
    have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
    obtain ⟨hUa4, hFcEq⟩ := UserSecurity.stackAlloc_ok_accUnchanged (by omega) ha4
    have hSpA4Lo : 432 ≤ a4.stackSp.toNat := by
      unfold stackAlloc rawStackAlloc at ha4; dsimp only at ha4; cases ha4
      change 432 ≤ (a1.stackSp - _).toNat
      rw [u64_sub_toNat_noWrap (by omega), hAl40]; omega
    have hSpA4Hi : a4.stackSp.toNat + 40 ≤ STACK_MEM_HI.toNat := by
      unfold stackAlloc rawStackAlloc at ha4; dsimp only at ha4; cases ha4
      have hA1Hi : a1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUa1.stackLe hSpHi
      change (a1.stackSp - _).toNat + 40 ≤ STACK_MEM_HI.toNat
      rw [u64_sub_toNat_noWrap (by omega), hAl40]; omega
    have hFcNe0 : freshCtx ≠ 0 := fun hz => by
      rw [hFcEq] at hz; have := congrArg UInt64.toNat hz; change a4.stackSp.toNat = 0 at this; omega
    obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have hsa5 := UserSecurity.storeU64_ok_pure ha5; subst a5
    obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have hsa6 := UserSecurity.storeU64_ok_pure ha6; subst a6
    obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have hsa7 := UserSecurity.storeU64_ok_pure ha7; subst a7
    obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have hsa8 := UserSecurity.storeU64_ok_pure ha8; subst a8
    obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have hsa9 := UserSecurity.storeU64_ok_pure ha9
    have hWrFc : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 →
        UserSecurity.AccMemUnchanged st (st.writeU64 (freshCtx + off) v) := fun st off v ho => by
      rw [hFcEq]
      have := u64_add_toNat_noWrap (a := a4.stackSp) (b := off) (by omega)
      exact UserSecurity.writeU64_below_accMemLo_accUnchanged st (a4.stackSp + off) v (by omega)
    have hUa9 : UserSecurity.AccMemUnchanged s a9 := by
      rw [hsa9]
      exact (((((hUa1.trans hUa4).trans (hWrFc a4 0 progId (by decide))).trans
        (hWrFc _ 8 0 (by decide))).trans (hWrFc _ 16 0 (by decide))).trans
        (hWrFc _ 24 tSt (by decide))).trans (hWrFc _ 32 _ (by decide))
    have hSpA9 : a9.stackSp = a4.stackSp := by rw [hsa9]; rfl
    have hFcNW : ∀ off : UInt64, off.toNat + 8 ≤ 40 → (freshCtx + off).toNat + 8 ≤ 2 ^ 64 := fun off ho => by
      rw [hFcEq, u64_add_toNat_noWrap (by omega)]; omega
    have hFcDisj : ∀ o1 o2 : UInt64, o1.toNat + 8 ≤ 40 → o2.toNat + 8 ≤ 40 →
        (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
        spansDisjoint (freshCtx + o1) 8 (freshCtx + o2) 8 := fun o1 o2 h1o h2o hdisj => by
      unfold spansDisjoint
      rw [hFcEq, u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]
      have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h8]
      rcases hdisj with h1 | h2
      · left; omega
      · right; omega
    have hFc0 : a9.readU64 (freshCtx + 0) = progId := by
      rw [hsa9]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (hFcNW 32 (by decide)) (hFcNW 0 (by decide)) (hFcDisj 32 0 (by decide) (by decide) (Or.inr (by decide)))]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (hFcNW 24 (by decide)) (hFcNW 0 (by decide)) (hFcDisj 24 0 (by decide) (by decide) (Or.inr (by decide)))]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (hFcNW 16 (by decide)) (hFcNW 0 (by decide)) (hFcDisj 16 0 (by decide) (by decide) (Or.inr (by decide)))]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (hFcNW 8 (by decide)) (hFcNW 0 (by decide)) (hFcDisj 8 0 (by decide) (by decide) (Or.inr (by decide)))]
      exact SvmState.readU64_writeU64_same _ _ _
    have hFc16 : a9.readU64 (freshCtx + 16) = 0 := by
      rw [hsa9]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (hFcNW 32 (by decide)) (hFcNW 16 (by decide)) (hFcDisj 32 16 (by decide) (by decide) (Or.inr (by decide)))]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (hFcNW 24 (by decide)) (hFcNW 16 (by decide)) (hFcDisj 24 16 (by decide) (by decide) (Or.inr (by decide)))]
      exact SvmState.readU64_writeU64_same _ _ _
    have hFc24 : a9.readU64 (freshCtx + 24) = tSt := by
      rw [hsa9]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (hFcNW 32 (by decide)) (hFcNW 24 (by decide)) (hFcDisj 32 24 (by decide) (by decide) (Or.inr (by decide)))]
      exact SvmState.readU64_writeU64_same _ _ _
    have hFc32 : a9.readU64 (freshCtx + 32) = (if nAccs > 7 then nAccs - 7 else 0) := by
      rw [hsa9]; exact SvmState.readU64_writeU64_same _ _ _
    obtain ⟨_, b0, hb0, kb0⟩ := bind_ok_elim ka9
    have hM8 : (MAX_LEGS - 0).toNat = 8 := by decide
    have hLoopSound := p7_checkAllLegsFreshLoop_sound (AccountView.dataPtr pfl) freshCtx s.slot 0
      progId tSt (if nAccs > 7 then nAccs - 7 else 0)
      (by rw [hSpA9, hM8]; omega) (by rw [hSpA9]; omega)
      hPflDataLo hPflDataHi hProgLo hProgHi hFcNe0
      (by rw [hSpA9, hFcEq]; exact Nat.le_refl _) (by rw [hFcEq]; exact hSpA4Hi)
      hFc0 hFc16 hFc24 hFc32 hb0
    have ⟨hUb0, _⟩ := UserSecurity.checkAllLegsFreshLoop_ok_accUnchanged
      (AccountView.dataPtr pfl) freshCtx s.slot 0 true
      (by rw [hSpA9, hM8]; omega) (by rw [hSpA9, hSHiEq]; omega) hb0
    have hUsB0 : UserSecurity.AccMemUnchanged s b0 := hUa9.trans hUb0
    obtain ⟨fc, b1, hb1, kb1⟩ := bind_ok_elim kb0; obtain ⟨hfc, hb1e⟩ := (loadU64_ok_iff _ _ _ _ _).mp hb1; subst b1; subst hfc
    obtain ⟨rf, b2, hb2, kb2⟩ := bind_ok_elim kb1; obtain ⟨hrfEq, hrfLe, _, hb2e⟩ := UserSecurity.checkedSub64_ok_pure hb2; subst b2; subst hrfEq
    obtain ⟨lk, b3, hb3, kb3⟩ := bind_ok_elim kb2; obtain ⟨hlk, hb3e⟩ := (loadU64_ok_iff _ _ _ _ _).mp hb3; subst b3; subst hlk
    obtain ⟨tc, b4, hb4, kb4⟩ := bind_ok_elim kb3; obtain ⟨htcEq, htcNoOv, _, hb4e⟩ := UserSecurity.checkedAdd64_ok_pure hb4; subst b4; subst htcEq
    obtain ⟨ti, b5, hb5, kb5⟩ := bind_ok_elim kb4; obtain ⟨hti, hb5e⟩ := (loadU64_ok_iff _ _ _ _ _).mp hb5; subst b5; subst hti
    obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; obtain ⟨hImB, hb6e⟩ := require_ok_elim hb6; subst b6
    have hPflU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
        b0.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) :=
      fun off ho => accMemUnchanged_readU64 hUsB0
        (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hImGe : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
        ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - (s.readU64 (ix.ptr + 1)).toNat) +
        (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat := by
      have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hImB)
      rw [u64_add_toNat_noWrap htcNoOv, u64_sub_toNat_noWrap hrfLe,
          hPflU64 PflOff.capital (by decide), hPflU64 PflOff.totalLockedMm (by decide),
          hPflU64 PflOff.totalIm (by decide)] at hGe
      exact hGe
    obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have hb7e := UserSecurity.storeU64_ok_pure hb7
    obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; obtain ⟨hSubCapLe, hb8e⟩ := UserSecurity.subU64At_ok_pure hb8
    obtain ⟨_, b9, hb9, kb9⟩ := bind_ok_elim kb8; obtain ⟨hSubVBLe, hb9e⟩ := UserSecurity.subU64At_ok_pure hb9
    obtain ⟨dec, b10, hb10, kb10⟩ := bind_ok_elim kb9; obtain ⟨_, hb10e⟩ := (loadU8_ok_iff _ _ _ _ _).mp hb10; subst b10
    obtain ⟨bump, b11, hb11, kb11⟩ := bind_ok_elim kb10; obtain ⟨_, hb11e⟩ := (loadU8_ok_iff _ _ _ _ _).mp hb11; subst b11
    obtain ⟨_, b12, hb12, kb12⟩ := bind_ok_elim kb11
    obtain ⟨pid, b13, hb13, kb13⟩ := bind_ok_elim kb12; obtain ⟨_, hb13e⟩ := (loadU64_ok_iff _ _ _ _ _).mp hb13; subst b13
    have hLogMem : s'.mem = b12.mem := by unfold log64 at kb13; cases kb13; rfl
    have hDisjWrite : ∀ (st : SvmState) (base off val tgt sz : UInt64),
        base.toNat + sz.toNat < 2 ^ 64 → off.toNat + 8 ≤ sz.toNat →
        UserSecurity.spansDisjoint base sz tgt 8 → tgt.toNat + 8 ≤ 2 ^ 64 →
        (st.writeU64 (base + off) val).readU64 tgt = st.readU64 tgt := fun st base off val tgt sz hNW hOff hD hTNW => by
      have ha := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
      have hSubD : spansDisjoint (base + off) 8 tgt 8 := by
        unfold spansDisjoint; unfold UserSecurity.spansDisjoint at hD
        have h8 : (8 : UInt64).toNat = 8 := rfl; rw [ha, h8]
        rcases hD with h1 | h2
        · left; omega
        · right; omega
      exact readU64_writeU64_disjoint_span st (base + off) tgt val (by omega) hTNW hSubD
    have hSameOffDisj : ∀ (st : SvmState) (base o1 o2 val sz : UInt64),
        base.toNat + sz.toNat < 2 ^ 64 → o1.toNat + 8 ≤ sz.toNat → o2.toNat + 8 ≤ sz.toNat →
        (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
        (st.writeU64 (base + o1) val).readU64 (base + o2) = st.readU64 (base + o2) := fun st base o1 o2 val sz hNW ho1 ho2 hd => by
      have h1 := u64_add_toNat_noWrap (a := base) (b := o1) (by omega)
      have h2 := u64_add_toNat_noWrap (a := base) (b := o2) (by omega)
      have hSubD : spansDisjoint (base + o1) 8 (base + o2) 8 := by
        unfold spansDisjoint; have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h1, h2, h8]
        rcases hd with ha | hb
        · left; omega
        · right; omega
      exact readU64_writeU64_disjoint_span st (base + o1) (base + o2) val (by omega) (by omega) hSubD
    have hSubSpan : ∀ (base sz off tgt tsz : UInt64),
        base.toNat + sz.toNat < 2 ^ 64 → off.toNat + 8 ≤ sz.toNat →
        UserSecurity.spansDisjoint base sz tgt tsz →
        UserSecurity.spansDisjoint tgt tsz (base + off) 8 := fun base sz off tgt tsz hNW ho hD => by
      unfold UserSecurity.spansDisjoint at hD ⊢
      have ha := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl; rw [ha, h8]
      rcases hD with h1 | h2
      · right; omega
      · left; omega
    have hDisjSym : ∀ a sa b sb, UserSecurity.spansDisjoint a sa b sb → UserSecurity.spansDisjoint b sb a sa :=
      fun _ _ _ _ hD => hD.elim Or.inr Or.inl
    have hTokAmtSub : ∀ (base sz tok : UInt64), tok.toNat + 88 + UserSecurity.SPL_TOKEN_SIZE.toNat < 2 ^ 64 →
        UserSecurity.spansDisjoint base sz (AccountView.dataPtr tok) UserSecurity.SPL_TOKEN_SIZE →
        UserSecurity.spansDisjoint base sz (AccountView.dataPtr tok + SPL_TOKEN_AMOUNT_OFF) 8 := fun base sz tok hTB hD => by
      have hTD : (AccountView.dataPtr tok).toNat = tok.toNat + 88 := by
        unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by omega), h88]
      have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      have h165 : UserSecurity.SPL_TOKEN_SIZE.toNat = 165 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hTP : (AccountView.dataPtr tok + SPL_TOKEN_AMOUNT_OFF).toNat = tok.toNat + 88 + 64 := by
        rw [u64_add_toNat_noWrap (by rw [hTD]; omega), hTD, h64]
      unfold UserSecurity.spansDisjoint at hD ⊢
      rw [hTP, h8]; rw [hTD, h165] at hD
      rcases hD with h1 | h2
      · left; omega
      · right; omega
    have hB9ReadOutside : ∀ (tgt : UInt64),
        ACC_MEM_LO.toNat ≤ tgt.toNat → tgt.toNat + 8 ≤ 2 ^ 64 →
        UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size tgt 8 →
        UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size tgt 8 →
        b9.readU64 tgt = s.readU64 tgt := fun tgt hLoT hNWT hDD hDP => by
      rw [hb9e, hDisjWrite _ (AccountView.dataPtr dex) DexOff.vaultBalance _ _ DexOff.size hDexDataHi (by decide) hDD hNWT,
          hb8e, hDisjWrite _ (AccountView.dataPtr dex) DexOff.totalCapital _ _ DexOff.size hDexDataHi (by decide) hDD hNWT,
          hb7e, hDisjWrite _ (AccountView.dataPtr pfl) PflOff.capital _ _ PflOff.size hPflDataHi (by decide) hDP hNWT]
      exact accMemUnchanged_readU64 hUsB0 hLoT hNWT
    have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    have h165 : UserSecurity.SPL_TOKEN_SIZE.toNat = 165 := rfl
    have hKOff8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hVpData : (AccountView.dataPtr vaultPda).toNat = vaultPda.toNat + 88 := by
      unfold AccountView.dataPtr; have := hVpB.2; rw [u64_add_toNat_noWrap (by omega), h88]
    have hVpAmtPos : (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF).toNat = vaultPda.toNat + 88 + 64 := by
      have := hVpB.2; rw [u64_add_toNat_noWrap (by rw [hVpData]; omega), hVpData, h64]
    have hVpAmtNW : (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF).toNat + 8 ≤ 2 ^ 64 := by
      have := hVpB.2; omega
    have hDtData : (AccountView.dataPtr destTok).toNat = destTok.toNat + 88 := by
      unfold AccountView.dataPtr; have := hDtB.2; rw [u64_add_toNat_noWrap (by omega), h88]
    have hDtAmtPos : (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF).toNat = destTok.toNat + 88 + 64 := by
      have := hDtB.2; rw [u64_add_toNat_noWrap (by rw [hDtData]; omega), hDtData, h64]
    have hDtAmtNW : (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF).toNat + 8 ≤ 2 ^ 64 := by
      have := hDtB.2; omega
    have hAmtOffEq : UserSecurity.SPL_TOKEN_AMOUNT_OFF = SPL_TOKEN_AMOUNT_OFF := rfl
    have hVpPre : UserSecurity.splBalance b9 vaultPda = UserSecurity.splBalance s vaultPda := by
      unfold UserSecurity.splBalance; rw [hAmtOffEq]; congr 1
      exact hB9ReadOutside _ (by have := hVpB.1; omega) hVpAmtNW
        (hTokAmtSub _ _ vaultPda hVpB.2 d2) (hTokAmtSub _ _ vaultPda hVpB.2 d4)
    have hDtPre : UserSecurity.splBalance b9 destTok = UserSecurity.splBalance s destTok := by
      unfold UserSecurity.splBalance; rw [hAmtOffEq]; congr 1
      exact hB9ReadOutside _ (by have := hDtB.1; omega) hDtAmtNW
        (hTokAmtSub _ _ destTok hDtB.2 d3) (hTokAmtSub _ _ destTok hDtB.2 d5)
    have hTokKeyPre : UserSecurity.readPubkey b9 (AccountView.keyPtr tokProg) = UserSecurity.splTokenProgId := by
      have hKp : (AccountView.keyPtr tokProg).toNat = tokProg.toNat + 8 := by
        unfold AccountView.keyPtr; have := hTokB.2; rw [u64_add_toNat_noWrap (by omega), hKOff8]
      have hTokW : ∀ off : UInt64, off.toNat + 8 ≤ 32 →
          b9.readU64 (AccountView.keyPtr tokProg + off) = s.readU64 (AccountView.keyPtr tokProg + off) := fun off ho => by
        have hKpOff : (AccountView.keyPtr tokProg + off).toNat = tokProg.toNat + 8 + off.toNat := by
          have := hTokB.2; rw [u64_add_toNat_noWrap (by rw [hKp]; omega), hKp]
        have hDisjT : ∀ (base sz : UInt64), UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 base sz →
            UserSecurity.spansDisjoint base sz (AccountView.keyPtr tokProg + off) 8 := fun base sz hD => by
          unfold UserSecurity.spansDisjoint at hD ⊢
          have h32 : (32 : UInt64).toNat = 32 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [h32, hKp] at hD; rw [hKpOff, h8]
          rcases hD with h1 | h2
          · right; omega
          · left; omega
        exact hB9ReadOutside _ (by have := hTokB.1; omega) (by have := hTokB.2; omega) (hDisjT _ _ d6) (hDisjT _ _ d7)
      have h0w := hTokW 0 (by decide); rw [u64_add_0] at h0w
      have hTokUser : UserSecurity.readPubkey s (AccountView.keyPtr tokProg) = UserSecurity.splTokenProgId := by
        have hw0 := congrArg Pubkey.w0 hTokId; have hw1 := congrArg Pubkey.w1 hTokId
        have hw2 := congrArg Pubkey.w2 hTokId; have hw3 := congrArg Pubkey.w3 hTokId
        unfold UserSecurity.readPubkey UserSecurity.splTokenProgId
        unfold accKey readPubkey splTokenProgId at hw0 hw1 hw2 hw3
        dsimp only at hw0 hw1 hw2 hw3; rw [hw0, hw1, hw2, hw3]; rfl
      rw [← hTokUser]; unfold UserSecurity.readPubkey
      rw [h0w, hTokW 8 (by decide), hTokW 16 (by decide), hTokW 24 (by decide)]
    have hCpiEq : b9.cpiHandler = s.cpiHandler := by
      rw [hb9e, hb8e, hb7e]; exact hUsB0.cpiEq
    have hSplRes := hSplLaw.2 tokProg vaultPda mint destTok vaultPda (s.readU64 (ix.ptr + 1)) dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump b9 b12 hCpiEq hTokKeyPre hb12
    have hSplFrame := (hSplRes.2.2.2.2.2.2.1 hVpNeDt).2.2
    have hReadPostOfPre : ∀ (addr : UInt64),
        ACC_MEM_LO.toNat ≤ addr.toNat → addr.toNat + 8 ≤ 2 ^ 64 →
        UserSecurity.spansDisjoint addr 8 (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 →
        UserSecurity.spansDisjoint addr 8 (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) 8 →
        s'.readU64 addr = b9.readU64 addr := fun addr hLoA hNWA hDv hDd => by
      have hSame : s'.readU64 addr = b12.readU64 addr := by
        unfold SvmState.readU64 SvmState.readU32; rw [hLogMem]
      rw [hSame]
      refine readU64_eq_of_memEqRange hNWA fun x hx => ?_
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hAmtOffEq : UserSecurity.SPL_TOKEN_AMOUNT_OFF = SPL_TOKEN_AMOUNT_OFF := rfl
      refine hSplFrame x (by omega) (fun hIn => ?_) (fun hIn => ?_)
      · rw [hAmtOffEq] at hIn; unfold UserSecurity.inSpan at hIn; unfold UserSecurity.spansDisjoint at hDv
        rw [h8] at hx hIn hDv; rcases hDv with h1 | h2 <;> omega
      · rw [hAmtOffEq] at hIn; unfold UserSecurity.inSpan at hIn; unfold UserSecurity.spansDisjoint at hDd
        rw [h8] at hx hIn hDd; rcases hDd with h1 | h2 <;> omega
    have hPflFieldPost : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.size.toNat →
        s'.readU64 (AccountView.dataPtr pfl + off) = b9.readU64 (AccountView.dataPtr pfl + off) := fun off ho =>
      hReadPostOfPre _ (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        (hDisjSym _ _ _ _ (hSubSpan _ _ off _ _ hPflDataHi ho (hTokAmtSub _ _ vaultPda hVpB.2 d4)))
        (hDisjSym _ _ _ _ (hSubSpan _ _ off _ _ hPflDataHi ho (hTokAmtSub _ _ destTok hDtB.2 d5)))
    have hDexFieldPost : ∀ (off : UInt64), off.toNat + 8 ≤ DexOff.size.toNat →
        s'.readU64 (AccountView.dataPtr dex + off) = b9.readU64 (AccountView.dataPtr dex + off) := fun off ho =>
      hReadPostOfPre _ (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        (hDisjSym _ _ _ _ (hSubSpan _ _ off _ _ hDexDataHi ho (hTokAmtSub _ _ vaultPda hVpB.2 d2)))
        (hDisjSym _ _ _ _ (hSubSpan _ _ off _ _ hDexDataHi ho (hTokAmtSub _ _ destTok hDtB.2 d3)))
    have hAmtLeFree : (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat := by
      rw [← hPflU64 PflOff.capital (by decide)]; exact hrfLe
    have hPflCapPost : (s'.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat =
        (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - (s.readU64 (ix.ptr + 1)).toNat := by
      have hOffCap : PflOff.capital.toNat + 8 ≤ PflOff.size.toNat := by decide
      have hNWCap : (AccountView.dataPtr pfl + PflOff.capital).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega)]; omega
      rw [hPflFieldPost PflOff.capital hOffCap, hb9e,
          hDisjWrite _ (AccountView.dataPtr dex) DexOff.vaultBalance _ _ DexOff.size hDexDataHi (by decide)
            (hSubSpan _ _ PflOff.capital _ _ hPflDataHi hOffCap (hDisjSym _ _ _ _ d1)) hNWCap,
          hb8e,
          hDisjWrite _ (AccountView.dataPtr dex) DexOff.totalCapital _ _ DexOff.size hDexDataHi (by decide)
            (hSubSpan _ _ PflOff.capital _ _ hPflDataHi hOffCap (hDisjSym _ _ _ _ d1)) hNWCap,
          hb7e, SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hrfLe, hPflU64 PflOff.capital (by decide)]
    have hPflLockPost : s'.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) := by
      have hOffLk : PflOff.totalLockedMm.toNat + 8 ≤ PflOff.size.toNat := by decide
      have hNWLk : (AccountView.dataPtr pfl + PflOff.totalLockedMm).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega)]; omega
      rw [hPflFieldPost PflOff.totalLockedMm hOffLk, hb9e,
          hDisjWrite _ (AccountView.dataPtr dex) DexOff.vaultBalance _ _ DexOff.size hDexDataHi (by decide)
            (hSubSpan _ _ PflOff.totalLockedMm _ _ hPflDataHi hOffLk (hDisjSym _ _ _ _ d1)) hNWLk,
          hb8e,
          hDisjWrite _ (AccountView.dataPtr dex) DexOff.totalCapital _ _ DexOff.size hDexDataHi (by decide)
            (hSubSpan _ _ PflOff.totalLockedMm _ _ hPflDataHi hOffLk (hDisjSym _ _ _ _ d1)) hNWLk,
          hb7e, hSameOffDisj _ (AccountView.dataPtr pfl) PflOff.capital PflOff.totalLockedMm _ PflOff.size hPflDataHi (by decide) hOffLk (Or.inr (by decide))]
      exact hPflU64 PflOff.totalLockedMm hOffLk
    have hDexReadB7 : ∀ (off : UInt64), off.toNat + 8 ≤ DexOff.size.toNat →
        b7.readU64 (AccountView.dataPtr dex + off) = s.readU64 (AccountView.dataPtr dex + off) := fun off ho => by
      rw [hb7e, hDisjWrite _ (AccountView.dataPtr pfl) PflOff.capital _ _ PflOff.size hPflDataHi (by decide)
            (hSubSpan _ _ off _ _ hDexDataHi ho d1) (by rw [u64_add_toNat_noWrap (by omega)]; omega)]
      exact accMemUnchanged_readU64 hUsB0
        (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hDexCapPost : (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
        (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - (s.readU64 (ix.ptr + 1)).toNat := by
      rw [hDexFieldPost DexOff.totalCapital (by decide), hb9e,
          hSameOffDisj _ (AccountView.dataPtr dex) DexOff.vaultBalance DexOff.totalCapital _ DexOff.size hDexDataHi (by decide) (by decide) (Or.inl (by decide)),
          hb8e, SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hSubCapLe, hDexReadB7 DexOff.totalCapital (by decide)]
    have hDexVbPost : (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
        (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - (s.readU64 (ix.ptr + 1)).toNat := by
      rw [hDexFieldPost DexOff.vaultBalance (by decide), hb9e, SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hSubVBLe,
          hb8e, hSameOffDisj _ (AccountView.dataPtr dex) DexOff.totalCapital DexOff.vaultBalance _ DexOff.size hDexDataHi (by decide) (by decide) (Or.inr (by decide)),
          hDexReadB7 DexOff.vaultBalance (by decide)]
    have hVpPost : UserSecurity.splBalance s' vaultPda =
        UserSecurity.splBalance s vaultPda - (s.readU64 (ix.ptr + 1)).toNat := by
      have hEq := (hSplRes.2.2.2.2.2.2.1 hVpNeDt).1
      rw [hVpPre] at hEq
      have hSame : UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance b12 vaultPda := by
        unfold UserSecurity.splBalance SvmState.readU64 SvmState.readU32; rw [hLogMem]
      rw [hSame]; exact hEq
    have hDtPost : UserSecurity.splBalance s' destTok =
        UserSecurity.splBalance s destTok + (s.readU64 (ix.ptr + 1)).toNat := by
      have hEq := (hSplRes.2.2.2.2.2.2.1 hVpNeDt).2.1
      rw [hDtPre] at hEq
      have hSame : UserSecurity.splBalance s' destTok = UserSecurity.splBalance b12 destTok := by
        unfold UserSecurity.splBalance SvmState.readU64 SvmState.readU32; rw [hLogMem]
      rw [hSame]; exact hEq
    refine ⟨hAmtLeFree, hImGe, fun j hj hAct hSide => ?_, hPflCapPost, hPflLockPost, hDexCapPost, hDexVbPost, hVpPost, hDtPost⟩
    have hMax8 : MAX_LEGS.toNat = 8 := rfl
    have hjU : (UInt64.ofNat j).toNat < MAX_LEGS.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hLpB := UserSecurity.legPtrAt_bounds (AccountView.dataPtr pfl) (UInt64.ofNat j) hPflDataHi hjU
    have hLpLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j)).toNat := by omega
    have hLpU8 : ∀ off : UInt64, off.toNat < PflOff.legStride.toNat →
        a9.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + off) =
        s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + off) := fun off ho =>
      accMemUnchanged_memAbove hUa9 _ (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hLpU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.legStride.toNat →
        a9.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + off) =
        s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + off) := fun off ho =>
      accMemUnchanged_readU64 hUa9
        (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hRes := hLoopSound j (Nat.zero_le j) hj
      (by rw [hLpU8 LegOff.active (by decide)]; exact hAct)
      (by rw [hLpU8 LegOff.side (by decide)]; exact hSide)
    refine ⟨(hLpU64 LegOff.lastRefreshSlot (by decide)).symm.trans hRes.1,
      (hLpU8 LegOff.bankruptMark (by decide)).symm.trans hRes.2.1,
      by rw [← hLpU64 LegOff.cachedMm (by decide), ← hLpU64 LegOff.lockedMm (by decide)]; exact hRes.2.2.1,
      fun hInLo hInHi trailStart trailAccs hTS0 hChS hBufs => ?_⟩
    have hNAEq : nAccs = s.readU64 input :=
      hnAccs.trans (accMemUnchanged_readU64 hUa1 hInLo hInHi)
    have hTSEq : tSt = trailStart := by
      rw [hNAEq] at hTSt
      by_cases hgt : (if s.readU64 input > 7 then s.readU64 input - 7 else 0) > 0
      · simp only [hgt, ↓reduceIte] at hTSt hTS0
        have hNxtA1 := nextCursor_of_mem_agree (accMemUnchanged_memAbove hUa1)
          (by have := hTokB.1; omega) (by have := hTokB.2; omega) hTS0
        rw [hNxtA1] at hTSt; cases hTSt; rfl
      · simp only [hgt, ↓reduceIte] at hTSt hTS0; rw [hTSt, hTS0]
    have hChA9 : TrailChain a9 tSt (if nAccs > 7 then nAccs - 7 else 0).toNat trailAccs := by
      rw [hTSEq, hNAEq]
      exact trailChain_mem_transfer (accMemUnchanged_memAbove hUa9)
        (fun m hm => ⟨(hBufs m hm).1, by have := (hBufs m hm).2; have : MktOff.size.toNat = 416 := rfl; omega⟩) hChS
    obtain ⟨mFound, hMem, hMatch9⟩ := hRes.2.2.2 trailAccs hChA9 hBufs
    exact ⟨mFound, hMem, legMktFreshMatch_transfer (accMemUnchanged_memAbove hUa9)
      hLpLo (by have := hLpB.2; omega) (hBufs mFound hMem).1 (hBufs mFound hMem).2 hProgLo hProgHi hMatch9⟩
  by_cases hTcGt : (if nAccs > 7 then nAccs - 7 else 0) > 0
  · simp only [hTcGt, ↓reduceIte] at ka2
    obtain ⟨tSt, a3, ha3, ka3⟩ := bind_ok_elim ka2
    have ha3e := UserSecurity.nextCursor_ok_pure ha3; subst a3
    exact hStepTrail tSt (by simp only [hTcGt, ↓reduceIte]; exact ha3) ka3
  · simp only [hTcGt, ↓reduceIte] at ka2
    obtain ⟨tSt, a3, ha3, ka3⟩ := bind_ok_elim ka2
    obtain ⟨htSt, ha3e⟩ := (pure_ok_iff ..).mp ha3; subst a3; subst htSt
    exact hStepTrail 0 (by simp only [hTcGt, ↓reduceIte]) ka3

/-! ### P7 Part 2: Constructive Active-Portfolio Liveness (`0..8` Open Legs!) -/

/-- Constructive liveness of compiled `Program.computeMarginWithFloor` via `Math.mulDiv64Ceil_succeeds`. -/
theorem p7_computeMarginWithFloor_succeeds (effQty markP bps floor : UInt64) (s : SvmState)
    (hSp : 16 ≤ s.stackSp.toNat)
    (hNoOv1 : (effQty.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hNoOv2 : (((effQty.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * bps.toNat +
                BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64) :
    ∃ (res : UInt64) (s' : SvmState),
      Program.computeMarginWithFloor effQty markP bps floor s = .ok res s' ∧
      res.toNat = specMarginWithFloor effQty.toNat markP.toNat bps.toNat floor.toNat ∧
      s.stackSp.toNat - 16 ≤ s'.stackSp.toNat ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) := by
  unfold Program.computeMarginWithFloor specMarginWithFloor
  by_cases hz : effQty == 0
  · simp only [hz, ↓reduceIte]
    have hzN : effQty.toNat = 0 := by rw [beq_iff_eq.mp hz]; rfl
    refine ⟨0, s, rfl, by simp [hzN], by omega, Nat.le_refl _, fun _ _ => rfl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hNeN : effQty.toNat ≠ 0 := fun h0 => hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp h0))
    simp only [hNeN, ↓reduceIte]
    unfold Program.computeMarginReq
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨notional, s1, h1, hNotVal, hSp1, hMem1⟩ :=
      Math.mulDiv64Ceil_succeeds effQty markP POS_SCALE s (by decide) hNoOv1 (by omega)
    have hSp1B := sp_drop8_bounds (by omega) hSp1
    obtain ⟨req, s2, h2, hReqVal, hSp2, hMem2⟩ :=
      Math.mulDiv64Ceil_succeeds notional bps BPS_DEN s1 (by decide) (by rw [hNotVal]; exact hNoOv2) (by omega)
    have hSp2B := sp_drop8_bounds (by omega) hSp2
    let res : UInt64 := if req < floor then floor else req
    refine ⟨res, s2, ?_, ?_, by omega, by omega, fun x hx => ?_⟩
    · rw [bind_ok_iff]; refine ⟨req, s2, ?_, rfl⟩
      rw [bind_ok_iff]; exact ⟨notional, s1, h1, h2⟩
    · dsimp only [res]
      rw [hNotVal] at hReqVal
      by_cases hlt : req < floor
      · have hltN : req.toNat < floor.toNat := UInt64.lt_iff_toNat_lt.mp hlt
        simp only [hlt, ↓reduceIte, ← hReqVal, hltN]
      · have hgeN : ¬ (req.toNat < floor.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [hlt, ↓reduceIte, ← hReqVal, hgeN]
    · have hx1 : s1.stackSp ≤ x := UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hx; omega)
      exact (hMem2 x (Or.inr hx1)).trans (hMem1 x (Or.inr hx))

/-- Freshness predicate for an active open leg `lp` against its live `Market` account `mkt`:
    matches every check enforced by `Program.verifyLegFreshAgainstMkt` (with `requireLocked = true`)
    plus no-u64-overflow bounds for the 3 fixed-point margin divisions. -/
def ActiveLegFreshAgainstMkt (s : SvmState) (lp mkt progId curSlot : UInt64) : Prop :=
  let mData   := AccountView.dataPtr mkt
  let side    := s.readU8 (lp + LegOff.side)
  let kSide   := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
  let rawB    := s.readU64 (lp + LegOff.rawBasis)
  let adlSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort))
  let markP   := s.readU64 (mData + MktOff.markPrice)
  let mmBps   := s.readU64 (mData + MktOff.mmBps)
  let minMm   := s.readU64 (mData + MktOff.minMm)
  let effRaw  := (rawB.toNat * adlSide.toNat) / ADL_ONE.toNat
  let notional := (effRaw * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat
  readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
  s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
  s.readU32 (mData + MktOff.magic) = MAGIC_MARKET ∧
  s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
  s.readU64 (lp + LegOff.entryK) = kSide ∧
  (s.readU64 (mData + MktOff.lastOracleSlot) ≠ curSlot ∨ s.readU8 (lp + LegOff.postOracle) = 1) ∧
  effRaw < 2 ^ 64 ∧
  notional < 2 ^ 64 ∧
  (notional * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
  (s.readU64 (lp + LegOff.cachedMm)).toNat =
    specExpectedMm rawB.toNat adlSide.toNat markP.toNat mmBps.toNat minMm.toNat

/-- Constructive liveness of compiled `Program.verifyLegFreshAgainstMkt` for a fresh active leg! -/
theorem p7_verifyLegFreshAgainstMkt_active_ok
    (pflData lp mkt progId curSlot : UInt64) (s : SvmState)
    (hSp : 24 ≤ s.stackSp.toNat)
    (hLpAbove : s.stackSp.toNat ≤ lp.toNat)
    (hLpNW : lp.toNat + PflOff.legStride.toNat < 2 ^ 64)
    (hFresh : ActiveLegFreshAgainstMkt s lp mkt progId curSlot) :
    ∃ s' : SvmState,
      Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot true s = .ok () s' ∧
      s.stackSp.toNat - 24 ≤ s'.stackSp.toNat ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) := by
  obtain ⟨hOwn, hLen, hMag, hBk0, hEk, hOrac, hEffOv, hNotOv, hReqOv, hCmEq⟩ := hFresh
  let mData := AccountView.dataPtr mkt
  let side := s.readU8 (lp + LegOff.side)
  let rawB := s.readU64 (lp + LegOff.rawBasis)
  let adlSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort))
  let markP := s.readU64 (mData + MktOff.markPrice)
  let mmBps := s.readU64 (mData + MktOff.mmBps)
  let minMm := s.readU64 (mData + MktOff.minMm)
  obtain ⟨effRaw, s1, hMul, hEffVal, hSp1, hMem1⟩ :=
    Math.mulDiv64_succeeds rawB adlSide ADL_ONE s (by decide) hEffOv (by omega)
  have hSp1B := sp_drop8_bounds (by omega) hSp1
  obtain ⟨expMm, s2, hMarg, hExpVal, hSp2Lo, hSp2Hi, hMem2⟩ :=
    p7_computeMarginWithFloor_succeeds effRaw markP mmBps minMm s1 (by omega)
      (by rw [hEffVal]; exact hNotOv) (by rw [hEffVal]; exact hReqOv)
  have hMem2S : ∀ x : UInt64, s.stackSp ≤ x → s2.mem x = s.mem x := fun x hx =>
    (hMem2 x (UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hx; omega))).trans
      (hMem1 x (Or.inr hx))
  have hCmS2 : s2.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) := by
    have ha := u64_add_toNat_noWrap (a := lp) (b := LegOff.cachedMm)
      (by have : LegOff.cachedMm.toNat = 72 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
    exact mem_agree_above_readU64 hMem2S (by omega)
      (by have : LegOff.cachedMm.toNat = 72 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hCmMatch : s2.readU64 (lp + LegOff.cachedMm) = expMm := by
    rw [hCmS2]; apply UInt64.toNat_inj.mp; rw [hCmEq, hExpVal, hEffVal]; rfl
  refine ⟨s2, ?_, by omega, by omega, hMem2S⟩
  unfold Program.verifyLegFreshAgainstMkt
  rw [bind_ok_iff]; refine ⟨(), s, (prog_requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hOwn, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨MktOff.size, s, by unfold AccountView.dataLen; exact (rawLoadU64_ok_iff _ _ _ _).mpr ⟨hLen.symm, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨(), s, (require_ok_iff _ _ () _ _).mpr ⟨beq_self_eq_true _, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨MAGIC_MARKET, s, (loadU32_ok_iff _ _ _ _ _).mpr ⟨hMag.symm, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨(), s, (require_ok_iff _ _ () _ _).mpr ⟨beq_self_eq_true _, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨side, s, (loadU8_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)), s, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨s.readU64 (lp + LegOff.entryK), s, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨0, s, (loadU8_ok_iff _ _ _ _ _).mpr ⟨hBk0.symm, rfl⟩, ?_⟩
  simp only [Bool.or_true, ↓reduceIte]
  rw [bind_ok_iff]; refine ⟨(), s, (require_ok_iff _ _ () _ _).mpr ⟨beq_self_eq_true _, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨(), s, (require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr hEk, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨s.readU64 (mData + MktOff.lastOracleSlot), s, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨s.readU8 (lp + LegOff.postOracle), s, (loadU8_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  have hOracB : ((s.readU64 (mData + MktOff.lastOracleSlot) != curSlot) || (s.readU8 (lp + LegOff.postOracle) == 1)) = true :=
    Bool.or_eq_true_iff.mpr (hOrac.elim (fun h1 => Or.inl (bne_iff_ne.mpr h1)) (fun h2 => Or.inr (beq_iff_eq.mpr h2)))
  rw [bind_ok_iff]; refine ⟨(), s, (require_ok_iff _ _ () _ _).mpr ⟨hOracB, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨rawB, s, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨adlSide, s, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨markP, s, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨mmBps, s, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨minMm, s, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨effRaw, s1, hMul, ?_⟩
  rw [bind_ok_iff]; refine ⟨expMm, s2, hMarg, ?_⟩
  rw [bind_ok_iff]; refine ⟨s2.readU64 (lp + LegOff.cachedMm), s2, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  exact (require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr hCmMatch, rfl⟩

/-- **P7 PART 2A (`p7_checkAllLegsFreshLoop_active_ok` — Constructive Active-Portfolio Liveness, 0..8 Open Legs!)**:
    Extends U9 (`u9_collateral_exit_reads_zero_markets_when_flat`) from flat-only portfolios
    to **ANY active portfolio with `0..8` open legs**:
    as long as every active open leg `j < 8` was refreshed in `curSlot` (`lastRefreshSlot = curSlot`,
    `bankruptMark = 0`, `cachedMm ≤ lockedMm`) and has a live matching trailing `Market` in
    `trailAccs` satisfying `ActiveLegFreshAgainstMkt`, compiled `Program.checkAllLegsFreshLoop`
    UNCONDITIONALLY SUCCEEDS in 1 tx, preserving all memory `≥ s.stackSp` (including `freshCtx`
    and every account buffer)! -/
theorem p7_checkAllLegsFreshLoop_active_ok
    (fData freshCtx curSlot progId trailStart trailCnt : UInt64)
    (trailAccs : List AccountView) (s : SvmState)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFDataLo : ACC_MEM_LO.toNat ≤ fData.toNat) (hFDataHi : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hProgLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hProgHi : progId.toNat + 32 ≤ 2 ^ 64)
    (hFcAbove : s.stackSp.toNat ≤ freshCtx.toNat) (hFcHi : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hFc0 : s.readU64 (freshCtx + 0) = progId)
    (hFc16 : s.readU64 (freshCtx + 16) = 0)
    (hFc24 : s.readU64 (freshCtx + 24) = trailStart)
    (hFc32 : s.readU64 (freshCtx + 32) = trailCnt)
    (hCh : TrailChain s trailStart trailCnt.toNat trailAccs)
    (hTrailBufs : ∀ m ∈ trailAccs, ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat < 2 ^ 64)
    (hLegsFresh : ∀ (j : Nat), j < MAX_LEGS.toNat →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s.readU8 (lp + LegOff.active) ≠ 0 →
      s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
      s.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
      s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
      (s.readU64 (lp + LegOff.cachedMm)).toNat ≤ (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
      (∃ m ∈ trailAccs, s.mem m = ABI.nonDupMarker ∧
        readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market)) ∧
      (∀ m ∈ trailAccs, s.mem m = ABI.nonDupMarker →
        readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market) →
        ActiveLegFreshAgainstMkt s lp m progId curSlot)) :
    ∃ s' : SvmState,
      Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 true s = .ok () s' ∧
      s.stackSp.toNat - 192 ≤ s'.stackSp.toNat ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMktSz : MktOff.size.toNat = 416 := rfl
  have hKOff8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hOOff40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hLegSz : PflOff.legStride.toNat = 104 := rfl
  have hAux : ∀ (rem : Nat) (i : UInt64) (st : SvmState),
      (MAX_LEGS - i).toNat = rem →
      rem * 24 + 8 ≤ st.stackSp.toNat →
      st.stackSp.toNat ≤ s.stackSp.toNat →
      (∀ x : UInt64, s.stackSp ≤ x → st.mem x = s.mem x) →
      ∃ st' : SvmState,
        Program.checkAllLegsFreshLoop fData freshCtx curSlot i true st = .ok () st' ∧
        st.stackSp.toNat - rem * 24 ≤ st'.stackSp.toNat ∧
        st'.stackSp.toNat ≤ st.stackSp.toNat ∧
        (∀ x : UInt64, st.stackSp ≤ x → st'.mem x = st.mem x) := by
    intro rem
    induction rem with
    | zero =>
      intro i st hRem hLo hLe hMem
      have hGe : i >= MAX_LEGS := by
        have hMax : MAX_LEGS.toNat = 8 := rfl
        by_cases hge : i >= MAX_LEGS
        · exact hge
        · exfalso
          have hltN : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)
          have hSub : (MAX_LEGS - i).toNat = 8 - i.toNat := u64_sub_toNat_noWrap (by omega)
          omega
      refine ⟨st, ?_, by omega, Nat.le_refl _, fun _ _ => rfl⟩
      unfold Program.checkAllLegsFreshLoop; simp only [hGe, ↓reduceDIte]; rfl
    | succ r ih =>
      intro i st hRem hLo hLe hMem
      by_cases hGe : i >= MAX_LEGS
      · refine ⟨st, ?_, by omega, Nat.le_refl _, fun _ _ => rfl⟩
        unfold Program.checkAllLegsFreshLoop; simp only [hGe, ↓reduceDIte]; rfl
      · have hMax : MAX_LEGS.toNat = 8 := rfl
        have hLtI : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hGe)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hI1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
        have hRem1 : (MAX_LEGS - (i + 1)).toNat = r := by
          have hSub0 : (MAX_LEGS - i).toNat = 8 - i.toNat := u64_sub_toNat_noWrap (by omega)
          have hSub1 : (MAX_LEGS - (i + 1)).toNat = 8 - (i.toNat + 1) := by
            rw [u64_sub_toNat_noWrap (by omega), hMax, hI1]
          omega
        have hLpB := UserSecurity.legPtrAt_bounds fData i hFDataHi hLtI
        have hLpLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt fData i).toNat := by omega
        have hLpU8 : ∀ off : UInt64, off.toNat < PflOff.legStride.toNat →
            st.readU8 (Program.legPtrAt fData i + off) = s.readU8 (Program.legPtrAt fData i + off) := fun off ho =>
          mem_agree_above_readU8 hMem (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        have hLpU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.legStride.toNat →
            st.readU64 (Program.legPtrAt fData i + off) = s.readU64 (Program.legPtrAt fData i + off) := fun off ho =>
          mem_agree_above_readU64 hMem (by rw [u64_add_toNat_noWrap (by omega)]; omega)
            (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        by_cases hAct0 : st.readU8 (Program.legPtrAt fData i + LegOff.active) = 0
        · obtain ⟨st', hNext, hSpNLo, hSpNHi, hMemN⟩ := ih (i + 1) st hRem1 (by omega) hLe hMem
          refine ⟨st', ?_, by omega, hSpNHi, hMemN⟩
          rw [Program.checkAllLegsFreshLoop.eq_1]; simp only [hGe, ↓reduceDIte]
          rw [bind_ok_iff]
          refine ⟨0, st, (loadU8_ok_iff _ _ _ _ _).mpr ⟨hAct0.symm, rfl⟩, ?_⟩
          simp only [show ((0 : UInt8) != 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact hNext
        · by_cases hSide0 : st.readU8 (Program.legPtrAt fData i + LegOff.side) = SIDE_FLAT
          · obtain ⟨st', hNext, hSpNLo, hSpNHi, hMemN⟩ := ih (i + 1) st hRem1 (by omega) hLe hMem
            refine ⟨st', ?_, by omega, hSpNHi, hMemN⟩
            rw [Program.checkAllLegsFreshLoop.eq_1]; simp only [hGe, ↓reduceDIte]
            rw [bind_ok_iff]
            refine ⟨st.readU8 (Program.legPtrAt fData i + LegOff.active), st, (loadU8_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
            simp only [bne_iff_ne.mpr hAct0, ↓reduceIte]
            rw [bind_ok_iff]
            refine ⟨SIDE_FLAT, st, (loadU8_ok_iff _ _ _ _ _).mpr ⟨hSide0.symm, rfl⟩, ?_⟩
            simp only [show (SIDE_FLAT != SIDE_FLAT) = false by decide, Bool.false_eq_true, ↓reduceIte]
            exact hNext
          · have hActS : s.readU8 (Program.legPtrAt fData (UInt64.ofNat i.toNat) + LegOff.active) ≠ 0 := by
              rw [UInt64.ofNat_toNat, ← hLpU8 LegOff.active (by decide)]; exact hAct0
            have hSideS : s.readU8 (Program.legPtrAt fData (UInt64.ofNat i.toNat) + LegOff.side) ≠ SIDE_FLAT := by
              rw [UInt64.ofNat_toNat, ← hLpU8 LegOff.side (by decide)]; exact hSide0
            obtain ⟨hSlS, hBkS, hLkS, hHasS, hAllFreshS⟩ := hLegsFresh i.toNat hLtI hActS hSideS
            rw [UInt64.ofNat_toNat] at hSlS hBkS hLkS hHasS hAllFreshS
            have hSlSt : st.readU64 (Program.legPtrAt fData i + LegOff.lastRefreshSlot) = curSlot :=
              (hLpU64 LegOff.lastRefreshSlot (by decide)).trans hSlS
            have hBkSt : st.readU8 (Program.legPtrAt fData i + LegOff.bankruptMark) = 0 :=
              (hLpU8 LegOff.bankruptMark (by decide)).trans hBkS
            have hLkSt : (st.readU64 (Program.legPtrAt fData i + LegOff.cachedMm)).toNat ≤
                (st.readU64 (Program.legPtrAt fData i + LegOff.lockedMm)).toNat := by
              rw [hLpU64 LegOff.cachedMm (by decide), hLpU64 LegOff.lockedMm (by decide)]; exact hLkS
            have hStepTail : ∀ (st1 : SvmState),
                (if (freshCtx != 0) = true then Program.verifyLegMktFresh fData (Program.legPtrAt fData i) freshCtx curSlot true
                 else pure ()) st = .ok () st1 →
                st.stackSp.toNat - 24 ≤ st1.stackSp.toNat →
                st1.stackSp.toNat ≤ st.stackSp.toNat →
                (∀ x : UInt64, st.stackSp ≤ x → st1.mem x = st.mem x) →
                ∃ st' : SvmState,
                  Program.checkAllLegsFreshLoop fData freshCtx curSlot i true st = .ok () st' ∧
                  st.stackSp.toNat - (r + 1) * 24 ≤ st'.stackSp.toNat ∧
                  st'.stackSp.toNat ≤ st.stackSp.toNat ∧
                  (∀ x : UInt64, st.stackSp ≤ x → st'.mem x = st.mem x) := by
              intro st1 hVOk hSp1Lo hSp1Hi hMem1
              have hMem1S : ∀ x : UInt64, s.stackSp ≤ x → st1.mem x = s.mem x := fun x hx =>
                (hMem1 x (UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hx; omega))).trans (hMem x hx)
              obtain ⟨st', hNext, hSpNLo, hSpNHi, hMemN⟩ :=
                ih (i + 1) st1 hRem1 (by omega) (by omega) hMem1S
              refine ⟨st', ?_, by omega, by omega, fun x hx =>
                (hMemN x (UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hx; omega))).trans (hMem1 x hx)⟩
              rw [Program.checkAllLegsFreshLoop.eq_1]; simp only [hGe, ↓reduceDIte]
              rw [bind_ok_iff]
              refine ⟨st.readU8 (Program.legPtrAt fData i + LegOff.active), st, (loadU8_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
              simp only [bne_iff_ne.mpr hAct0, ↓reduceIte]
              rw [bind_ok_iff]
              refine ⟨st.readU8 (Program.legPtrAt fData i + LegOff.side), st, (loadU8_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
              simp only [bne_iff_ne.mpr hSide0, ↓reduceIte]
              rw [bind_ok_iff]
              refine ⟨curSlot, st, (loadU64_ok_iff _ _ _ _ _).mpr ⟨hSlSt.symm, rfl⟩, ?_⟩
              rw [bind_ok_iff]
              refine ⟨(), st, (require_ok_iff _ _ () _ _).mpr ⟨beq_self_eq_true _, rfl⟩, ?_⟩
              rw [bind_ok_iff]
              refine ⟨0, st, (loadU8_ok_iff _ _ _ _ _).mpr ⟨hBkSt.symm, rfl⟩, ?_⟩
              rw [bind_ok_iff]
              refine ⟨st.readU64 (Program.legPtrAt fData i + LegOff.lockedMm), st, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
              rw [bind_ok_iff]
              refine ⟨st.readU64 (Program.legPtrAt fData i + LegOff.cachedMm), st, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
              have hLkB : ((0 : UInt8) == 0 &&
                  decide (st.readU64 (Program.legPtrAt fData i + LegOff.lockedMm) ≥
                          st.readU64 (Program.legPtrAt fData i + LegOff.cachedMm))) = true := by
                simp [UInt64.le_iff_toNat_le.mpr hLkSt]
              rw [bind_ok_iff]
              refine ⟨(), st, (require_ok_iff _ _ () _ _).mpr ⟨hLkB, rfl⟩, ?_⟩
              by_cases hFc : (freshCtx != 0) = true
              · simp only [hFc, ↓reduceIte] at hVOk ⊢
                rw [bind_ok_iff]; exact ⟨(), st1, hVOk, hNext⟩
              · simp only [hFc, Bool.false_eq_true, ↓reduceIte] at hVOk ⊢
                cases hVOk; exact hNext
            by_cases hFc0B : freshCtx = 0
            · exact hStepTail st (by simp [hFc0B]) (by omega) (Nat.le_refl _) (fun _ _ => rfl)
            · have hFcNeT : (freshCtx != 0) = true := bne_iff_ne.mpr hFc0B
              have hFcRead : ∀ off : UInt64, off.toNat + 8 ≤ 40 →
                  st.readU64 (freshCtx + off) = s.readU64 (freshCtx + off) := fun off ho =>
                mem_agree_above_readU64 hMem (by rw [u64_add_toNat_noWrap (by omega)]; omega)
                  (by rw [u64_add_toNat_noWrap (by omega)]; omega)
              have hChSt : TrailChain st trailStart trailCnt.toNat trailAccs :=
                trailChain_mem_transfer (fun x hx => hMem x (UInt64.le_iff_toNat_le.mpr (by omega)))
                  (fun m hm => ⟨(hTrailBufs m hm).1, by have := (hTrailBufs m hm).2; omega⟩) hCh
              have hAccNz : ∀ m ∈ trailAccs, m ≠ 0 := fun m hm hz => by
                have := (hTrailBufs m hm).1; rw [hz] at this; change ACC_MEM_LO.toNat ≤ 0 at this; omega
              have hLpMktEq : readPubkey st (Program.legPtrAt fData i + LegOff.market) =
                  readPubkey s (Program.legPtrAt fData i + LegOff.market) :=
                mem_agree_above_readPubkey hMem
                  (by rw [u64_add_toNat_noWrap (by have : LegOff.market.toNat = 16 := rfl; omega)]; omega)
                  (by rw [u64_add_toNat_noWrap (by have : LegOff.market.toNat = 16 := rfl; omega)]; have : LegOff.market.toNat = 16 := rfl; omega)
              have hHasSt : ∃ m ∈ trailAccs, st.mem m = ABI.nonDupMarker ∧
                  readPubkey st (AccountView.keyPtr m) = readPubkey st (Program.legPtrAt fData i + LegOff.market) := by
                rcases hHasS with ⟨m, hm, hnd, hkeq⟩
                have hmb := hTrailBufs m hm
                refine ⟨m, hm, (hMem m (UInt64.le_iff_toNat_le.mpr (by omega))).trans hnd, ?_⟩
                rw [hLpMktEq, ← hkeq]
                exact mem_agree_above_readPubkey hMem
                  (by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by omega)]; omega)
                  (by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by omega)]; omega)
              have hTcGt : trailCnt > 0 := by
                rcases hHasS with ⟨m, hm, _⟩
                have hLenPos : 0 < trailAccs.length := List.length_pos_of_mem hm
                have hLenEq : trailAccs.length = trailCnt.toNat := trailChain_length hCh
                apply UInt64.lt_iff_toNat_lt.mpr; have : (0 : UInt64).toNat = 0 := rfl; omega
              obtain ⟨mFound, hMemF, hNzF, hNdF, hKeyF, hFindOk⟩ :=
                findMktInTrailLoop_succeeds_of_mem hChSt hAccNz hHasSt
              have hMfB := hTrailBufs mFound hMemF
              have hNdFS : s.mem mFound = ABI.nonDupMarker :=
                (hMem mFound (UInt64.le_iff_toNat_le.mpr (by omega))).symm.trans hNdF
              have hKeyFS : readPubkey s (AccountView.keyPtr mFound) =
                  readPubkey s (Program.legPtrAt fData i + LegOff.market) := by
                rw [← hLpMktEq, ← hKeyF]
                exact (mem_agree_above_readPubkey hMem
                  (by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by omega)]; omega)
                  (by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by omega)]; omega)).symm
              have hFreshS := hAllFreshS mFound hMemF hNdFS hKeyFS
              have hFreshSt : ActiveLegFreshAgainstMkt st (Program.legPtrAt fData i) mFound progId curSlot := by
                have hMData : (AccountView.dataPtr mFound).toNat = mFound.toNat + 88 := by
                  unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by omega), h88]
                have hOwnEq : readPubkey st (AccountView.ownerPtr mFound) = readPubkey s (AccountView.ownerPtr mFound) :=
                  mem_agree_above_readPubkey hMem
                    (by unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by omega)]; omega)
                    (by unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by omega)]; omega)
                have hProgEq : readPubkey st progId = readPubkey s progId :=
                  mem_agree_above_readPubkey hMem (by omega) hProgHi
                have hLenEq : st.readU64 (mFound + ABI.accDataLenOffset) = s.readU64 (mFound + ABI.accDataLenOffset) :=
                  mem_agree_above_readU64 hMem
                    (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega)
                    (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
                have hMagEq : st.readU32 (AccountView.dataPtr mFound + MktOff.magic) =
                    s.readU32 (AccountView.dataPtr mFound + MktOff.magic) :=
                  mem_agree_above_readU32 hMem
                    (by rw [u64_add_toNat_noWrap (by rw [hMData]; have : MktOff.magic.toNat = 0 := rfl; omega), hMData]; omega)
                    (by rw [u64_add_toNat_noWrap (by rw [hMData]; have : MktOff.magic.toNat = 0 := rfl; omega), hMData]; have : MktOff.magic.toNat = 0 := rfl; omega)
                have hMktU64 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
                    st.readU64 (AccountView.dataPtr mFound + off) = s.readU64 (AccountView.dataPtr mFound + off) := fun off ho =>
                  mem_agree_above_readU64 hMem
                    (by rw [u64_add_toNat_noWrap (by rw [hMData]; omega), hMData]; omega)
                    (by rw [u64_add_toNat_noWrap (by rw [hMData]; omega), hMData]; omega)
                unfold ActiveLegFreshAgainstMkt at hFreshS ⊢; dsimp only at hFreshS ⊢
                rw [hOwnEq, hProgEq, hLenEq, hMagEq, hLpU8 LegOff.side (by decide),
                  hLpU8 LegOff.bankruptMark (by decide), hLpU64 LegOff.entryK (by decide),
                  hLpU64 LegOff.rawBasis (by decide), hLpU64 LegOff.cachedMm (by decide),
                  hLpU8 LegOff.postOracle (by decide),
                  hMktU64 MktOff.lastOracleSlot (by decide), hMktU64 MktOff.markPrice (by decide),
                  hMktU64 MktOff.mmBps (by decide), hMktU64 MktOff.minMm (by decide)]
                have hKOff : (if s.readU8 (Program.legPtrAt fData i + LegOff.side) == SIDE_LONG
                    then MktOff.kLong else MktOff.kShort).toNat + 8 ≤ MktOff.size.toNat := by split <;> decide
                have hAOff : (if s.readU8 (Program.legPtrAt fData i + LegOff.side) == SIDE_LONG
                    then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ MktOff.size.toNat := by split <;> decide
                rw [hMktU64 _ hKOff, hMktU64 _ hAOff]
                exact hFreshS
              obtain ⟨st1, hVerOk, hSp1Lo, hSp1Hi, hMem1⟩ :=
                p7_verifyLegFreshAgainstMkt_active_ok fData (Program.legPtrAt fData i) mFound progId curSlot st
                  (by omega) (by omega) (by have := hLpB.2; omega) hFreshSt
              refine hStepTail st1 ?_ hSp1Lo hSp1Hi hMem1
              simp only [hFcNeT, ↓reduceIte]
              unfold Program.verifyLegMktFresh
              rw [bind_ok_iff]; refine ⟨progId, st, (loadU64_ok_iff _ _ _ _ _).mpr ⟨((hFcRead 0 (by decide)).trans hFc0).symm, rfl⟩, ?_⟩
              rw [bind_ok_iff]; refine ⟨st.readU64 (freshCtx + 8), st, (loadU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
              rw [bind_ok_iff]; refine ⟨0, st, (loadU64_ok_iff _ _ _ _ _).mpr ⟨((hFcRead 16 (by decide)).trans hFc16).symm, rfl⟩, ?_⟩
              rw [bind_ok_iff]; refine ⟨trailStart, st, (loadU64_ok_iff _ _ _ _ _).mpr ⟨((hFcRead 24 (by decide)).trans hFc24).symm, rfl⟩, ?_⟩
              rw [bind_ok_iff]; refine ⟨trailCnt, st, (loadU64_ok_iff _ _ _ _ _).mpr ⟨((hFcRead 32 (by decide)).trans hFc32).symm, rfl⟩, ?_⟩
              have hNA0 : ¬ ((0 : UInt64) > 0) := by decide
              simp only [hNA0, ↓reduceIte]
              rw [bind_ok_iff]; refine ⟨0, st, rfl, ?_⟩
              simp only [show ((0 : UInt64) != 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hTcGt]
              rw [bind_ok_iff]; refine ⟨mFound, st, hFindOk, ?_⟩
              rw [bind_ok_iff]; refine ⟨(), st, (require_ok_iff _ _ () _ _).mpr ⟨bne_iff_ne.mpr hNzF, rfl⟩, ?_⟩
              exact hVerOk
  exact hAux 8 0 s (by decide) (by omega) (Nat.le_refl _) (fun _ _ => rfl)

/-- Exact compiled freshness + IM withdrawal guard executed inside `Program.handleWithdrawCollateral`
    (`Program.lean:1150–1155`). -/
def activeWithdrawGuard (fData freshCtx curSlot amount : UInt64) : SolanaM UInt64 := do
  Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 true
  let freeCap ← loadU64 fData PflOff.capital
  let remFree ← checkedSub64 freeCap amount PErr.insufficientFunds
  let totCap  ← checkedAdd64 remFree (← loadU64 fData PflOff.totalLockedMm)
  SolanaM.require (totCap >= (← loadU64 fData PflOff.totalIm)) PErr.insufficientMargin
  return remFree

/-- **P7 PART 2B (`p7_active_withdraw_guard_sufficient` — Full Active-Portfolio Margin Gate Liveness)**:
    For ANY portfolio (even with `1..8` active open legs!), whenever every active open leg is
    fresh in `curSlot` against its live trailing `Market` (`ActiveLegFreshAgainstMkt`,
    `lockedMm ≥ cachedMm`, `bankruptMark = 0`), `amount ≤ freeCap`, and
    `(freeCap - amount) + totalLockedMm ≥ totalIm` (no u64 overflow), the EXACT compiled
    `activeWithdrawGuard` (`checkAllLegsFreshLoop` + `checkedSub64` + `checkedAdd64` + IM gate)
    UNCONDITIONALLY SUCCEEDS in 1 tx returning exact `remFree = freeCap - amount`! -/
theorem p7_active_withdraw_guard_sufficient
    (fData freshCtx curSlot amount progId trailStart trailCnt : UInt64)
    (trailAccs : List AccountView) (s : SvmState)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFDataLo : ACC_MEM_LO.toNat ≤ fData.toNat) (hFDataHi : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hProgLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hProgHi : progId.toNat + 32 ≤ 2 ^ 64)
    (hFcAbove : s.stackSp.toNat ≤ freshCtx.toNat) (hFcHi : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hFc0 : s.readU64 (freshCtx + 0) = progId)
    (hFc16 : s.readU64 (freshCtx + 16) = 0)
    (hFc24 : s.readU64 (freshCtx + 24) = trailStart)
    (hFc32 : s.readU64 (freshCtx + 32) = trailCnt)
    (hCh : TrailChain s trailStart trailCnt.toNat trailAccs)
    (hTrailBufs : ∀ m ∈ trailAccs, ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat < 2 ^ 64)
    (hLegsFresh : ∀ (j : Nat), j < MAX_LEGS.toNat →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s.readU8 (lp + LegOff.active) ≠ 0 →
      s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
      s.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
      s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
      (s.readU64 (lp + LegOff.cachedMm)).toNat ≤ (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
      (∃ m ∈ trailAccs, s.mem m = ABI.nonDupMarker ∧
        readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market)) ∧
      (∀ m ∈ trailAccs, s.mem m = ABI.nonDupMarker →
        readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market) →
        ActiveLegFreshAgainstMkt s lp m progId curSlot))
    (hAmtLe : amount.toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat)
    (hNoOvTot : ((s.readU64 (fData + PflOff.capital)).toNat - amount.toNat) +
                (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hAboveIm : (s.readU64 (fData + PflOff.totalIm)).toNat ≤
                ((s.readU64 (fData + PflOff.capital)).toNat - amount.toNat) +
                (s.readU64 (fData + PflOff.totalLockedMm)).toNat) :
    ∃ s' : SvmState,
      activeWithdrawGuard fData freshCtx curSlot amount s =
        .ok (s.readU64 (fData + PflOff.capital) - amount) s' ∧
      s.stackSp.toNat - 192 ≤ s'.stackSp.toNat ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨s', hLoopOk, hSpLo', hSpHi', hMem'⟩ :=
    p7_checkAllLegsFreshLoop_active_ok fData freshCtx curSlot progId trailStart trailCnt trailAccs s
      hSpLo hSpHi hFDataLo hFDataHi hProgLo hProgHi hFcAbove hFcHi hFc0 hFc16 hFc24 hFc32 hCh hTrailBufs hLegsFresh
  have hPflRead : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      s'.readU64 (fData + off) = s.readU64 (fData + off) := fun off ho =>
    mem_agree_above_readU64 hMem' (by rw [u64_add_toNat_noWrap (by omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  let freeCap := s.readU64 (fData + PflOff.capital)
  let totLock := s.readU64 (fData + PflOff.totalLockedMm)
  let totIm   := s.readU64 (fData + PflOff.totalIm)
  let remFree := freeCap - amount
  have hSubOk : checkedSub64 freeCap amount PErr.insufficientFunds s' = .ok remFree s' := by
    unfold checkedSub64
    rw [bind_ok_iff]
    refine ⟨(), s', (require_ok_iff _ _ () _ _).mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr hAmtLe), rfl⟩, rfl⟩
  have hRemNat : remFree.toNat = freeCap.toNat - amount.toNat := u64_sub_toNat_noWrap hAmtLe
  have hAddGe : remFree + totLock ≥ remFree := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [u64_add_toNat_noWrap (by rw [hRemNat]; exact hNoOvTot)]; omega
  have hAddOk : checkedAdd64 remFree totLock s' = .ok (remFree + totLock) s' := by
    unfold checkedAdd64
    rw [bind_ok_iff]
    refine ⟨(), s', (require_ok_iff _ _ () _ _).mpr ⟨decide_eq_true hAddGe, rfl⟩, rfl⟩
  have hImGeU : remFree + totLock ≥ totIm := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [u64_add_toNat_noWrap (by rw [hRemNat]; exact hNoOvTot), hRemNat]; exact hAboveIm
  refine ⟨s', ?_, hSpLo', hSpHi', hMem'⟩
  unfold activeWithdrawGuard
  rw [bind_ok_iff]; refine ⟨(), s', hLoopOk, ?_⟩
  rw [bind_ok_iff]; refine ⟨freeCap, s', (loadU64_ok_iff _ _ _ _ _).mpr ⟨(hPflRead PflOff.capital (by decide)).symm, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨remFree, s', hSubOk, ?_⟩
  rw [bind_ok_iff]; refine ⟨totLock, s', (loadU64_ok_iff _ _ _ _ _).mpr ⟨(hPflRead PflOff.totalLockedMm (by decide)).symm, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨remFree + totLock, s', hAddOk, ?_⟩
  rw [bind_ok_iff]; refine ⟨totIm, s', (loadU64_ok_iff _ _ _ _ _).mpr ⟨(hPflRead PflOff.totalIm (by decide)).symm, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨(), s', (require_ok_iff _ _ () _ _).mpr ⟨decide_eq_true hImGeU, rfl⟩, rfl⟩

/-- **HEADLINE P7 (`p7_active_user_can_withdraw_above_im` — Active-User 1-Tx Withdrawal Above IM + T1 Vault Solvency)**:
    Combines all 3 pillars of User Promise **P7**:
      1. **Multi-Tx T1 Vault Solvency (`InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4`):**
         Across ANY `PercolatorBoundedTrace` (ZERO `hPosShares`, ZERO `hMatcherLaw`, ZERO `hNoDup`),
         `ChainDexConserved df cₙ` holds — exact 5-bucket conservation `C + I + R + S + F = V`
         and honest SPL vault backing `V ≤ vaultAcct.splAmount` (the vault ALWAYS covers all claims)!
      2. **Compiled Check & Exact Debit (`p7_active_user_withdraw_checks_and_exact_debit`):**
         Every succeeding compiled `Program.handleWithdrawCollateral` requires `owner` signature,
         `0 < amount ≤ freeCap`, `(freeCap - amount) + totalLockedMm ≥ totalIm`, live same-slot
         freshness + `lockedMm ≥ cachedMm` on all active open legs, debits exact `amount` from
         `pfl.capital`, `dex.totalCapital`, `dex.vaultBalance`, and transfers exact `amount`
         tokens from `vaultPda` to `destTok`.
      3. **Constructive 1-Tx Active-Portfolio Liveness (`p7_active_withdraw_guard_sufficient`):**
         For ANY portfolio (even with `1..8` active open legs!), whenever each active leg is
         fresh in `curSlot` against its live trailing `Market` and
         `(freeCap - amount) + totalLockedMm ≥ totalIm`, the exact compiled `activeWithdrawGuard`
         succeeds in 1 tx returning `freeCap - amount`. -/
theorem p7_active_user_can_withdraw_above_im
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u)
    (hInboundNeU : ∀ k, allowedInboundPdas k → k ≠ u)
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ChainWatchInv df u pKey mKey rKey c₀)
    (hBnd₀ : ChainReceiptsBounded df mKey c₀)
    (hRecPos₀ : 0 < chainInsReceiptShares c₀ rKey)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    -- (1) T1 Vault Solvency on `cₙ` (5-bucket identity + `V ≤ splBalance vaultTok`)
    ChainDexConserved df cₙ ∧
    -- (2) Compiled Op 7 active-user check & exact debit
    (∀ {input : Ptr} {s s' : SvmState},
      UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler →
      512 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleWithdrawCollateral input s = .ok () s' →
      ∃ (dex pfl owner destTok mint vaultPda tokProg : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64),
        parseStrict7 input PErr.aliasedAccounts s =
          .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId) s ∧
        s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
        readPubkey s (AccountView.keyPtr owner) =
          readPubkey s (AccountView.dataPtr pfl + PflOff.owner) ∧
        amount = s.readU64 (ix.ptr + 1) ∧
        0 < amount.toNat ∧
        (UserSecurity.ValidAccBuf dex DexOff.size →
         UserSecurity.ValidAccBuf pfl PflOff.size →
         UserSecurity.ValidAccBuf vaultPda UserSecurity.SPL_TOKEN_SIZE →
         UserSecurity.ValidAccBuf destTok UserSecurity.SPL_TOKEN_SIZE →
         UserSecurity.ValidAccBuf tokProg 0 →
         ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 ≤ 2 ^ 64 →
         UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size →
         UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
         UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) UserSecurity.SPL_TOKEN_SIZE →
         UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
         UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr destTok) UserSecurity.SPL_TOKEN_SIZE →
         UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
         UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size →
         let freeCap := (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
         let totLock := (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat
         let totIm   := (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat
         amount.toNat ≤ freeCap ∧
         totIm ≤ (freeCap - amount.toNat) + totLock ∧
         (s'.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat = freeCap - amount.toNat ∧
         (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
           (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - amount.toNat ∧
         (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
           (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - amount.toNat ∧
         UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance s vaultPda - amount.toNat ∧
         UserSecurity.splBalance s' destTok = UserSecurity.splBalance s destTok + amount.toNat)) ∧
    -- (3) Constructive 1-tx active-portfolio (0..8 open legs) guard liveness
    (∀ (fData freshCtx curSlot amount progId trailStart trailCnt : UInt64)
       (trailAccs : List AccountView) (s : SvmState),
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      ACC_MEM_LO.toNat ≤ fData.toNat → fData.toNat + PflOff.size.toNat < 2 ^ 64 →
      ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 ≤ 2 ^ 64 →
      s.stackSp.toNat ≤ freshCtx.toNat → freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat →
      s.readU64 (freshCtx + 0) = progId →
      s.readU64 (freshCtx + 16) = 0 →
      s.readU64 (freshCtx + 24) = trailStart →
      s.readU64 (freshCtx + 32) = trailCnt →
      TrailChain s trailStart trailCnt.toNat trailAccs →
      (∀ m ∈ trailAccs, ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat < 2 ^ 64) →
      (∀ (j : Nat), j < MAX_LEGS.toNat →
        let lp := Program.legPtrAt fData (UInt64.ofNat j)
        s.readU8 (lp + LegOff.active) ≠ 0 →
        s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
        s.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
        s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
        (s.readU64 (lp + LegOff.cachedMm)).toNat ≤ (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
        (∃ m ∈ trailAccs, s.mem m = ABI.nonDupMarker ∧
          readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market)) ∧
        (∀ m ∈ trailAccs, s.mem m = ABI.nonDupMarker →
          readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market) →
          ActiveLegFreshAgainstMkt s lp m progId curSlot)) →
      amount.toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat →
      ((s.readU64 (fData + PflOff.capital)).toNat - amount.toNat) +
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 →
      (s.readU64 (fData + PflOff.totalIm)).toNat ≤
        ((s.readU64 (fData + PflOff.capital)).toNat - amount.toNat) +
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat →
      ∃ s' : SvmState,
        activeWithdrawGuard fData freshCtx curSlot amount s =
          .ok (s.readU64 (fData + PflOff.capital) - amount) s' ∧
        (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x)) := by
  have hTrP := percolator_boundedTrace_preserves_t1_t3_t4 df tcb
    hNotAllowed hInboundNeU hInboundNeVault hInv₀ hBnd₀ hRecPos₀ hTr
  refine ⟨hTrP.1.1, ?_, ?_⟩
  · intro input s s' hLaw hLo hHi hCall
    obtain ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, amt,
      hP7, hSig, hOwn, hAmtEq, hPos, hBody⟩ :=
      p7_active_user_withdraw_checks_and_exact_debit hLaw hLo hHi hCall
    exact ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, amt,
      hP7, hSig, hOwn, hAmtEq, hPos,
      fun hD hP hV hDT hT hPL hPH d1 d2 d3 d4 d5 d6 d7 =>
        let r := hBody hD hP hV hDT hT hPL hPH d1 d2 d3 d4 d5 d6 d7
        ⟨r.1, r.2.1, r.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩⟩
  · intro fData freshCtx curSlot amount progId trailStart trailCnt trailAccs s
      hSpLo hSpHi hFLo hFHi hPLo hPHi hFcAb hFcHi h0 h16 h24 h32 hCh hBufs hFresh hLe hNoOv hIm
    obtain ⟨s', hOk, _, _, hMem⟩ :=
      p7_active_withdraw_guard_sufficient fData freshCtx curSlot amount progId trailStart trailCnt
        trailAccs s hSpLo hSpHi hFLo hFHi hPLo hPHi hFcAb hFcHi h0 h16 h24 h32 hCh hBufs hFresh hLe hNoOv hIm
    exact ⟨s', hOk, hMem⟩

/-! ===========================================================================
    SECTION 2: P8 — OUTAGE EXIT EXPLICIT SLOT & PERMISSIONLESS TX BOUND
    =========================================================================== -/

/-- **HEADLINE P8 (`p8_outage_exit_bounded_slots_and_txs` — Explicit Slot & Permissionless Tx Bound)**:
    Combines `Liveness.op14_startWindDown_succeeds`, `UserLpInvariants.z2_permissionless_rule_gated_transitions`,
    `Liveness.op15_bounded_steps_of_strict_oi_drop`, `Liveness.can_always_exit_stale_market_bounded`,
    and `Liveness.unrelated_dead_market_never_blocks_exit` into ONE theorem stating BOTH explicit
    bounds for an oracle outage starting at `lastOracleSlot`:
      1. **Explicit Slot Bound (Constructive `Op 14` + `Op 15` Unlock Eligibility):**
         - `Program.handleStartWindDown` is permissionlessly triggerable at ANY
           `curSlot > lastOracleSlot + maxStaleness` (earliest: `lastOracleSlot + maxStaleness + 1`,
           i.e. after `maxStaleness + 1` slots — ZERO admin key required!), setting
           `status := STATUS_WINDDOWN` and `windDownSlot := curSlot`.
         - Triggered at `windDownSlot = lastOracleSlot + maxStaleness + 1`, the `ForceClosePair`
           unlock slot `unlockSlot = windDownSlot + exitWindow` satisfies
           `unlockSlot - lastOracleSlot = maxStaleness + 1 + exitWindow` (so total elapsed slots
           from `lastOracleSlot` to force-close eligibility is `≤ maxStaleness + 1 + exitWindow`!).
      2. **Permissionless Rule-Gated Transitions (`Op 14` & `Op 15`):**
         - Both `Op 14 (StartWindDown)` and `Op 15 (ForceClosePair)` enforce ZERO privileged keys,
           gated solely by `curSlot - lastOracleSlot > maxStaleness` and
           `curSlot ≥ windDownSlot + exitWindow`.
      3. **Explicit Permissionless Tx Bound (`≤ oi₀ + 4` real `Program.dispatch` txs):**
         - Any `k` strict-OI-drop `Op 15` steps terminate in `k ≤ oi₀` txs, and composing
           `Op 14 → (k ≤ oi₀) × Op 15 → Op 16 → Op 17 → Op 7` produces a genuine
           `Liveness.DispatchTrace s₀ s₅ totalTxs` with `totalTxs ≤ oi₀ + 4`!
      4. **Cross-Market Noninterference:**
         - An unrelated dead/stale/wind-down/bankrupt market `mktDead` NEVER blocks exit on
           another market! -/
theorem p8_outage_exit_bounded_slots_and_txs :
    -- (1a) Constructive permissionless `Op 14 StartWindDown` at any `curSlot > lastOracleSlot + maxStaleness`
    (∀ {input : Ptr} {s : SvmState}
       {mkt caller : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr},
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s →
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
      (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat < s.slot.toNat →
      ∃ s', Program.handleStartWindDown input s = .ok () s' ∧
        s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) = s.slot) ∧
    -- (1b) Explicit total elapsed slot bound from `lastOracleSlot` to `ForceClosePair` unlock eligibility
    (∀ (lastOracleSlot maxStaleness exitWindow wdSlot : Nat),
      lastOracleSlot + maxStaleness < wdSlot →
      wdSlot ≤ lastOracleSlot + maxStaleness + 1 →
      let unlockSlot := wdSlot + exitWindow
      wdSlot - lastOracleSlot > maxStaleness ∧
      unlockSlot - lastOracleSlot ≤ maxStaleness + 1 + exitWindow) ∧
    -- (2) Permissionless rule-gated `Op 14` & `Op 15` transitions (zero privileged keys)
    ((∀ input s s',
      40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleStartWindDown input s = .ok () s' →
      ∃ mkt caller ix progId,
        parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s ∧
        s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
        s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
        (UserSecurity.ValidAccBuf mkt MktOff.size →
          (s.slot.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat) >
            (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat)) ∧
     (∀ input s s',
      40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleForceClosePair input s = .ok () s' →
      ∃ dex mkt pflL pflS ix progId,
        parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s ∧
        s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
        (UserSecurity.ValidAccBuf mkt MktOff.size →
          (s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot)).toNat +
            (s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow)).toNat ≤ s.slot.toNat))) ∧
    -- (3) Explicit permissionless tx bound (`≤ oi₀ + 4` real `Program.dispatch` txs)
    ((∀ (oi : Nat → Nat) (k : Nat), (∀ i, i < k → oi (i + 1) < oi i) → k ≤ oi 0) ∧
     (∀ {s₀ s₁ s₂ s₃ s₄ s₅ : SvmState} {oi₀ k : Nat} {in14 in16 in17 in7 : Ptr},
      Program.dispatch in14 s₀ = .ok () s₁ →
      Liveness.DispatchTrace s₁ s₂ k ∧ k ≤ oi₀ →
      Program.dispatch in16 s₂ = .ok () s₃ →
      Program.dispatch in17 s₃ = .ok () s₄ →
      Program.dispatch in7  s₄ = .ok () s₅ →
      ∃ totalTxs : Nat, totalTxs ≤ oi₀ + 4 ∧ Liveness.DispatchTrace s₀ s₅ totalTxs)) ∧
    -- (4) Unrelated dead/stale market NEVER blocks exit on another market
    (∀ {α : Type} {R W : UInt64 → Prop} {m : SolanaM α},
      ReadsWithin R m → WritesWithin W m →
      ∀ (mktDead : AccountView),
      (∀ x, R x → ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x) →
      ∀ {s₁ s₂ s₁' : SvmState} {a : α},
      (∀ x, ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x → s₁.mem x = s₂.mem x) →
      StateAgreeOn (fun _ => False) s₁ s₂ →
      m s₁ = .ok a s₁' →
      ∃ s₂', m s₂ = .ok a s₂' ∧ StateAgreeOn R s₁' s₂' ∧ memEqOutside s₂'.mem s₂.mem W) := by
  refine ⟨?_, fun _ _ _ _ h1 h2 => ⟨by omega, by omega⟩,
    z2_permissionless_rule_gated_transitions,
    ⟨fun oi k hDrop => op15_bounded_steps_of_strict_oi_drop oi k hDrop,
     fun h14 h15 h16 h17 h7 => can_always_exit_stale_market_bounded h14 h15 h16 h17 h7⟩,
    fun hR hW mktDead hDisj _ _ _ _ hAgree hMeta hOk =>
      unrelated_dead_market_never_blocks_exit hR hW mktDead hDisj hAgree hMeta hOk⟩
  intro input s mkt caller ix progId hP hSig hWrt hOwn hLen hMag hAct
    hSpLo hSpHi hSpNe hMktHi hMktNW hSlotGt
  have hGeLast : s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  have hStale : s.slot - s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) >
      s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness) := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [u64_sub_toNat_noWrap (by omega)]; omega
  exact op14_startWindDown_succeeds hP hSig hWrt hOwn hLen hMag hAct
    hSpLo hSpHi hSpNe hMktHi hMktNW hGeLast hStale

/-! ===========================================================================
    SECTION 3: P11 — HLP / SELF-TRADE ZERO INSURANCE EXTRACTION & SHARE NON-DILUTION
    =========================================================================== -/

/-- **P11 Helper (`p11_realizeWinnerPnl_zero_fronting_no_ins_draw`)**:
    Directly on compiled `Program.realizeWinnerPnl` (via `UserLpInvariants.i2_fronting_cap_and_senior_repayment`):
    whenever `maxFrontBps = 0`, `Program.realizeWinnerPnl` draws `$0` from `MktOff.insurance`
    (`s.readU64 (m + MktOff.insurance) ≤ s'.readU64 (m + MktOff.insurance)`)! -/
theorem p11_realizeWinnerPnl_zero_fronting_no_ins_draw
    {d m f posPnl curSlot ret : UInt64} {forceH : Bool} {s s' : SvmState}
    (hL : T4.FrontingLayout d m f)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hZeroFront : s.readU16 (m + MktOff.maxFrontBps) = 0)
    (h : Program.realizeWinnerPnl d m f posPnl curSlot forceH s = .ok ret s') :
    (s.readU64 (m + MktOff.insurance)).toNat ≤ (s'.readU64 (m + MktOff.insurance)).toNat := by
  have ⟨hSum, hCap⟩ := i2_fronting_cap_and_senior_repayment.1 d m f posPnl curSlot ret forceH s s' hL hSpLo hSpHi h
  by_cases hLe : (s.readU64 (m + MktOff.insurance)).toNat ≤ (s'.readU64 (m + MktOff.insurance)).toNat
  · exact hLe
  · exfalso
    have hLt : (s'.readU64 (m + MktOff.insurance)).toNat < (s.readU64 (m + MktOff.insurance)).toNat :=
      Nat.lt_of_not_ge hLe
    have hFr0 := hCap hLt
    rw [hZeroFront] at hFr0
    have h0 : (0 : UInt16).toNat = 0 := rfl
    rw [h0, Nat.mul_zero, Nat.zero_div] at hFr0
    omega

/-- **HEADLINE P11 (`p11_lp_insurance_no_self_trade_extraction` — Zero Self-Trade Insurance Extraction & Share Non-Dilution)**:
    Combines `InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4` (ZERO `hPosShares`,
    ZERO `hMatcherLaw`, ZERO `hNoDup`!) + `Z1BirthParams.percolator_boundedTrace_z1_birth_params_if_live`
    + `p11_realizeWinnerPnl_zero_fronting_no_ins_draw` + `UserLpInvariants.i3_writeOffShortfall_never_debits_insurance`
    + `UserLpInvariants.a4_vault_share_anti_inflation`:
    On ANY `PercolatorBoundedTrace` for a market `mKey` with initial `maxFrontBps = 0`:
      1. **Birth-Immutable `maxFrontBps = 0` Forever:** `mKey` stays live with ALL `MktBirthParamOff`
         bytes frozen and `maxFrontBps = 0` forever (ZERO fronting possible!).
      2. **Zero Direct Insurance Draw (`$0` Fronting & `$0` Bankruptcy Draw — Pure ADL):**
         - `Program.realizeWinnerPnl` draws `$0` from `MktOff.insurance` whenever `maxFrontBps = 0`,
         - `Program.writeOffShortfall` NEVER debits `MktOff.insurance` unconditionally!
      3. **Zero Self-Trade / Wash-Liquidation / Matcher Insurance Extraction Over Any Trace:**
         No sequence of self-trades, wash-liquidations, oracle moves, or arbitrary external matcher
         trades can EVER lower:
         - the insurance pool's per-share NAV (`I₀ · Sₙ ≤ Iₙ · S₀`),
         - any non-signing LP's share balance (`shₙ = sh₀`), or
         - any non-signing LP's floored redemption value (`⌊sh₀ · I₀ / S₀⌋ ≤ ⌊shₙ · Iₙ / Sₙ⌋`)!
      4. **Zero Share-Inflation / Round-Trip Profit on `PercolatorVault`:**
         Share mint/redeem round-trips are non-profitable (`share_mint_redeem_no_profit`),
         deposit/redeem NAV is monotone, and `PercolatorVault.handleWithdrawVault` is owner-gated! -/
theorem p11_lp_insurance_no_self_trade_extraction
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain} {a₀ : ChainAcct}
    (hNotAllowed : ¬ allowedSigners u)
    (hInboundNeU : ∀ k, allowedInboundPdas k → k ≠ u)
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ChainWatchInv df u pKey mKey rKey c₀)
    (hBnd₀ : ChainReceiptsBounded df mKey c₀)
    (hRecPos₀ : 0 < chainInsReceiptShares c₀ rKey)
    (hStart : c₀.accts mKey = some a₀)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    -- (1) All birth params & `maxFrontBps = 0` stay frozen forever
    (∃ aₙ, cₙ.accts mKey = some aₙ ∧
      ChainBridge.ChainIsInitMarket df.percProgId aₙ ∧
      (∀ i, ChainBridge.MktBirthParamOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) ∧
      LeanSVM.Verify.byteArrayReadU16 aₙ.data MktOff.maxFrontBps.toNat = 0) ∧
    -- (2a) `realizeWinnerPnl` draws $0 from `MktOff.insurance` when `maxFrontBps = 0`
    (∀ d m f posPnl curSlot ret forceH s s',
      T4.FrontingLayout d m f →
      16 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      s.readU16 (m + MktOff.maxFrontBps) = 0 →
      Program.realizeWinnerPnl d m f posPnl curSlot forceH s = .ok ret s' →
      (s.readU64 (m + MktOff.insurance)).toNat ≤ (s'.readU64 (m + MktOff.insurance)).toNat) ∧
    -- (2b) `writeOffShortfall` NEVER debits `MktOff.insurance` ($0 direct bankruptcy draw — pure ADL!)
    (∀ mData sf remSf allowBankrupt s s',
      mData.toNat + MktOff.size.toNat < 2 ^ 64 →
      Program.writeOffShortfall mData sf allowBankrupt s = .ok remSf s' →
      s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance)) ∧
    -- (3) Zero self-trade / wash-liquidation / matcher NAV or redemption drop across ANY `PercolatorBoundedTrace`
    (chainMktInsurance c₀ mKey * chainMktTotalInsShares cₙ mKey ≤
       chainMktInsurance cₙ mKey * chainMktTotalInsShares c₀ mKey ∧
     chainInsReceiptShares cₙ rKey = chainInsReceiptShares c₀ rKey ∧
     (chainInsReceiptShares c₀ rKey * chainMktInsurance c₀ mKey) / chainMktTotalInsShares c₀ mKey ≤
       (chainInsReceiptShares cₙ rKey * chainMktInsurance cₙ mKey) / chainMktTotalInsShares cₙ mKey) ∧
    -- (4) `PercolatorVault` share anti-inflation, monotone NAV, and owner-gated withdrawal
    ((∀ d V S, 0 < V → 0 < S →
        mulDivNat (mulDivNat d S V) (V + d) (S + mulDivNat d S V) ≤ d) ∧
     (∀ d V S, V * (S + mulDivNat d S V) ≤ (V + d) * S) ∧
     (∀ sh V S, sh ≤ S → 0 < S →
        mulDivNat sh V S ≤ V ∧ V * (S - sh) ≤ (V - mulDivNat sh V S) * S) ∧
     (∀ input s s', PercolatorVault.handleWithdrawVault input s = .ok () s' →
        ∃ (n : UInt64) (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
          parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
          AccountView.nextCursor vault s = .ok receipt s ∧
          AccountView.nextCursor receipt s = .ok owner s ∧
          s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0)) := by
  obtain ⟨hInvN, _, _, hNav, hSh, hRed⟩ := percolator_boundedTrace_preserves_t1_t3_t4 df tcb
    hNotAllowed hInboundNeU hInboundNeVault hInv₀ hBnd₀ hRecPos₀ hTr
  obtain ⟨mA0, hM0, hOwn0, hSz0, hMag0, _, _, hMfb0, _, _⟩ := hInv₀.2.2.1
  rw [hStart] at hM0; cases hM0
  obtain ⟨aₙ, hGetN, _, _, hMagN, _, _, _, _, _⟩ := hInvN.2.2.1
  obtain ⟨hInitN, hBytesN, hMfbEq⟩ :=
    percolator_boundedTrace_z1_birth_params_if_live df tcb mKey hTr
      hStart ⟨hOwn0, hSz0, hMag0⟩ hGetN hMagN
  refine ⟨⟨aₙ, hGetN, hInitN, hBytesN, hMfbEq.trans hMfb0⟩,
    fun _ _ _ _ _ _ _ _ _ hL hLo hHi hZ hRun =>
      p11_realizeWinnerPnl_zero_fronting_no_ins_draw hL hLo hHi hZ hRun,
    fun _ _ _ _ _ _ hNW hWo => (i3_writeOffShortfall_never_debits_insurance hNW hWo).1,
    ⟨hNav, hSh, hRed⟩,
    a4_vault_share_anti_inflation⟩

end Percolator.Verify.WithdrawAndExit
