/-
  Companions.BufferTranche
  Creator first-loss tranche INSIDE a market's buffer (risk-v22.md §5.4; Khubair PROD-005).
  A companion over UNMODIFIED Toly Core (`percolator-lean` d8dee78) and UNMODIFIED Toly InsuranceModule (IM). Core and IM lines are cited at d8dee78;
  CI builds this ELF against Toly's a653dcf, whose Layout and InsuranceModule (the only Core modules this file imports) equal d8dee78's, and the e2e
  runs deploy Toly's d8dee78 Core and IM ELFs.
  Design record: `docs/btranche-design.md` in this repo (v7; DESIGN.md below means that file).

  Facts it builds on (all read at the pin):
  - Bad debt beyond a liquidated trader's capital is charged to `Market.buffer` (`B_m`) by `Liquidate` mode 0 (ACTIVE)
    or `ClearDeadLeg` (ACTIVE / WINDDOWN) (`Core/TradeAndLiqOps.lean:203,220,391-403`, `Core/Kernels.lean:697-707`); an empty
    buffer winds the market down (`:810-813`). Core charges LATE: it gives no bound on the time between "the loss exists" and the charge.
  - `RESOLVED` needs zero OI, raw basis and active legs (`Core/SimpleOps.lean:294-297`), has no charge path, and is absorbing
    (Toly's `MktBufStepLaw` first conjunct, defined `Verify/TypedBufferNavAndBounty.lean:110-115` and proven for the compiled Core
    ops in `Verify/TypedCoreLiveOpsDischarge.lean`, `compiled_core_liveOps_discharge_ins_buf_laws` :2842).
  - `B_m` is owned by the market's immutable `bufferAuth`, which the launcher pins to Toly's IM kind-1 pool PDA (IM:444). That pool
    is a plain pro-rata share pool, so the tranche sits ABOVE it as a DEPOSITOR: the tranche PDA `["btrn", cfg, bump]` is this program's single IM depositor (one IM receipt) and keeps a ledger of two classes over the NAV of that receipt:
      senior = stakers (per-user `TrancheReceipt`, shares), junior = the market creator (no shares, one number).
  - NAV is never trusted from our own books: `V = floor(receiptShares * Market.buffer / pool.totalShares)` is read live from IM +
    Core state, and the ledger is re-settled to it (`settle`) by the ops that touch the books (Sync, deposits, RequestExit, CompleteExit, JuniorWithdraw; not CancelExit, JuniorNotice or CloseReceipt), and `sv + jv = V` holds right after a settle (theorem `settle_conserves`; the junior-first loss step is refined to the UInt64 runtime, `lossSplitU_refines`) [CL-conserves].

  Waterfall (the ledger's rule for a settle, i.e. for a loss that Core has charged to the buffer; the issuer powers and the staging-account freeze
  of docs/btranche-design.md section 8.1 (STAKER-RISK) are outside it: they take value or block exits that the junior does not absorb):
  - when V is below the books, the loss is taken from JUNIOR first, down to 0, and only then from SENIOR (`settle_junior_first`; ledger rule, scope: docs/btranche-design.md section 8.1) [CL-junior-first];
  - a gain first restores the senior deficit (`claim - sv`), then the junior deficit (`jclaim - jv`), then `seniorGainBps` of the
    rest goes to senior (staker yield) and the remainder to junior (the creator's pay);
  - senior deposits need `jkeep * 10000 >= juniorMinBps * (sv + d)`, where `jkeep` is the junior that stays after an announced release (`juniorKept`; `ratio_iff`), and no open senior deficit (council r1 #3).

  v4 (council lean-buffertranche-r3; r1-r3 each failed by pricing losses Core had not charged yet): NO pricing of uncharged losses.
  v5 (council lean-buffertranche-r4): no strict mode; the junior release rule changed (docs/btranche-design.md section 6).
  v7 (council lean-buffertranche-r12 veto A5, decision PROD-028): a senior deposit that is not a re-seed (a re-seed: senior value 0 and at most the
  1000 dead shares, so the first deposit or one after the last real staker of a wiped-out class has left; priced at 1, not guarded) is refused (error 1090) when the shares it mints are worth more than 1 bp less than the credit; the rule and what
  it does not cover: docs/btranche-design.md section 8.1 (STAKER-RISK).
  v6 (council lean-buffertranche-r5): the junior release rule changed again (docs/btranche-design.md section 7.1, JUNIOR-RELEASE);
  `minJunior` is mandatory on every senior deposit [CL-minjunior].


  THE CREATOR'S JUNIOR IS A BOND (op 7 `JuniorWithdraw`, error 1088). The release rule (which market states, which amounts, the notice,
  the cushion, the FINAL case) and how a release is kept from racing a deposit are written in ONE place: docs/btranche-design.md section 7.1
  (JUNIOR-RELEASE). This header does not restate them.
  Proof index (names only; section 7.1 says what each covers): `gateCode` with `gate_open_iff`, `gate_nonzero_no_open_position`,
  `gate_final_only`, handler level `BufferTrancheVerify.junior_withdraw_gated`; `release_keeps_kept`; `notice_reaction_window`,
  `notice_use_bounded`; `no_deposit_while_usable`. The gate is O(1) reads of the pinned market.










  HOW LONG THE BOND CAN BE HELD (stated plainly): with real stakers, ANY single open position (any size, anyone's, a dead leg
  included) keeps the market OPEN [CL-open]. Core reaches `final` through WINDDOWN. Core starts WINDDOWN when the oracle goes stale (permissionless
  `StartWindDown`, `Core/SimpleOps.lean:272-284`), when a charge empties the buffer (`Core/Kernels.lean:810-813`), and in a Liquidate whose wipeout would
  leave the remaining OI below `ADL_MIN` (the ADL floor, `Core/TradeAndLiqOps.lean:351-362`); these are the start paths this record found. So
  while the oracle authority keeps the price fresh and one leg stays open, the junior stays locked unless one of those paths fires, possibly for the
  market's life. That is the product trade-off: the creator's capital stays in the ledger as the first loss for as long as Core could still charge (a rule of the ledger; its scope: docs/btranche-design.md section 8.1).
  STAKER EXITS: request, wait `exitDelay`, complete within `exitWindow` or expire (`ticket_no_standing_option`) [CL-ticket-window]; paid `min(live share, claim share at request)` (`senior_exit_capped`, `claim_cap_keeps_restoration`) [CL-exit-capped]. What can still refuse a completion is written in ONE place:
  docs/btranche-design.md section 8.1 (EXIT-LIVENESS). This header makes no liveness promise of its own.
  STAKER RESIDUAL beyond the junior (inherited from Toly's IM delayed exits, IM:615-645,777-779,786-833): a staker's shares stay
  exposed from request to completion (`exitDelay` .. `exitDelay + exitWindow` slots); a Core charge that lands after the completion is
  not theirs. For a charge no bigger than the junior, in the ledger model, an earlier completion costs the stayers nothing (`exit_before_charge_within_junior`) [CL-within-junior]. If a loss is LARGER than
  the whole junior and Core charges it only after a staker completed, its excess `e = c - jv` is shared by the stakers still present:
  the leaver escaped at most `x * e / SS + 1` atoms (`exit_before_charge_bound`; the +1 atom is attained by rounding), and the last stakers to stay can lose everything [CL-exit-bound]. Example (council r4 Risk R2): sv 100 (A 50, B 50),
  jv 20, uncharged loss 60. B stays, A's exit lands before the charge: A gets 50 (fair 30), B keeps 10 (fair 30); the junior's 20 is gone either way. The client's staker deposit path prints this with the live numbers and binds the deposit to the junior it showed
  (`client/btranche.ts` `quoteStakerDeposit` -> `stakerDeposit`, which sets `minJunior`).
  Removed: the v3 sweep, net view, oracle gate, the v1-v3 junior ticket, the v4 strict staker mode (1089 retired).
  Kept from v2/v3: ticket expiry window + value cap (r1 #1/#2), Init floors, deficit-open refusal (r1 #3), pinned program ids with a
  canonical-bump pins singleton (r1 #4, r2 #5), junior deposit fills the open junior deficit (r2 #2), claim-share cap (r2 #6).

  Other limits (documented, not hidden): the IM pool must have cooldown 0 and withdraw delay 0 (the delay lives here), so direct IM
  stakers on the same pool keep Toly's instant exits: they can leave ahead of a charge and raise the tranche's share of it by up to their own share (never counted in the junior, `foreign_stakers_never_hurt`) [CL-foreign]; the flat test trusts Core's five counters, which Core
  itself trusts for ResolveMarket / CloseAccount; a flat WINDDOWN market is classed FLAT (run Core's permissionless ResolveMarket
  first to reach FINAL); one pending exit per receipt; the cfg parameters are immutable after init (the ledger fields change with each op); the junior is exactly the launcher record's
  creator; the dead shares' value goes to the junior at FINAL once no real staker is left (so a gain that lands while the LAST
  staker's exit is pending, above that staker's cap, ends with the creator; the dead shares take part in senior gains while a real staker holds shares (a gain that lands with just the dead shares goes to the junior), and the first depositor pays 1000 atoms to them).

  SIMD-0460 (lane int-simd460): `liveNav` / `marketGate` test owner and size before they read the market, so a closed (deleted)
  market reads NAV 0 / FINAL instead of faulting (docs/btranche-design.md section 8.1, EXIT-LIVENESS).

  Instructions (1-byte opcode):
   0 InitTranche   1 DepositSenior   2 DepositJunior   3 Sync (permissionless)
   4 RequestExit   5 CompleteExit    6 CancelExit
   7 JuniorWithdraw (v4)   8 JuniorNotice (v5)
  10 CloseReceipt   11 InitPins

  v6 r12 (council lean-buffertranche-r6 #1, owner patch by lane lean-launcher-fix12): InitTranche binds the market INSTANCE.
  - `verifiedNow` (launcher r12, `Launcher.instanceBound`) requires the market Core-owned with the record's dex, the record's marketId
    and `oracleAuth` = the record's oracle PDA. BufferTranche's own `pool.marketId == mkt.marketId` does not bind the RECORD: a market
    closed and re-created at the same address gets a second IM pool at a lower bump (IM takes the bump from ix data, IM:421, :459)
    that names the new marketId (council r6 repro A1-A8).
  - `requireCanonicalBufPool`: the pool must be the market address's canonical kind-1 buffer pool PDA (badPool).
  - After InitTranche (r13, council lean-buffertranche-r7 note 2): `liveNav` and `marketGate` compare the market's owner, size, magic and
    marketId with the tranche's pool, NOT its dex. What that means for a market closed and re-created at the same address (on the same
    dex, or on another dex numbered up to the same marketId), what is and is not a value path, and the rows that run it (BT20, ATK8 in
    btranche-findings8) are written in ONE place: docs/btranche-design.md section 8.1 (FRESH-DEX RE-CREATE). Nothing is restated here.
    The identity rows BT17-BT20 and their mutants are listed in section 8.1 (rows) and in the next bullet.

  - r13 rows (lane lean-launcher-fix13): BT18b isolates verifiedNow's marketId conjunct (council r7 ATK-R7-1: M1 on a non-canonical pool,
    M2 re-created on the free canonical pool with the record's oracle PDA) and BT18c its dex conjunct (M2 on a fresh dex numbered up to
    the recorded marketId, canonical pool, the record's oracle PDA). Comments only; the ELF is r12c's (ci/btranche-elf-hashes.txt).
-/
import LeanSVM
import LeanSVM.Token2022
import Percolator.Layout
import Percolator.InsuranceModule
import Companions.Launcher

/-! ### Pure ledger model and its proofs (0 `sorry`, 0 custom axioms)

  Mirrors the runtime in `applySettle`, `seniorMint`, `seniorRedeem` over `Nat`. All numbers are token atoms. -/
namespace Companions.BufferTranche

structure Led where
  sv : Nat      -- senior class value
  claim : Nat   -- senior claim (restore target): sv ≤ claim
  jv : Nat      -- junior value
  jclaim : Nat  -- junior restore target (v2, council r1 #7): jv ≤ jclaim
deriving Repr

/-- Senior part (bps `g`) of a gain remainder `rem`, rounded down. -/
def sgOf (rem g : Nat) : Nat := rem * g / 10000

theorem sgOf_le (rem g : Nat) (h : g ≤ 10000) : sgOf rem g ≤ rem := by
  unfold sgOf
  apply Nat.div_le_of_le_mul
  calc rem * g ≤ rem * 10000 := Nat.mul_le_mul_left rem h
    _ = 10000 * rem := Nat.mul_comm rem 10000

/-- Re-attribute the live NAV `V` to the two classes. `g` = senior share (bps) of gains above the deficits.
    `hasSenior` = REAL senior shares exist (more than the dead shares; otherwise a gain has no senior holder and goes to
    junior, council r1 #7). Gain order (v2): restore the senior deficit `claim - sv`, then the junior deficit
    `jclaim - jv`, then split the rest `g` / `10000 - g`. -/
def settle (hasSenior : Bool) (g : Nat) (L : Led) (V : Nat) : Led :=
  if V < L.sv + L.jv then
    let loss := L.sv + L.jv - V
    let dj := min L.jv loss
    { sv := L.sv - (loss - dj), claim := L.claim, jv := L.jv - dj, jclaim := L.jclaim }
  else
    let gain := V - (L.sv + L.jv)
    if hasSenior then
      let r1 := min gain (L.claim - L.sv)
      let r2 := min (gain - r1) (L.jclaim - L.jv)
      let rem := gain - r1 - r2
      let sg := sgOf rem g
      { sv := L.sv + r1 + sg, claim := L.claim + sg, jv := L.jv + r2 + (rem - sg), jclaim := L.jclaim + (rem - sg) }
    else
      let r2 := min gain (L.jclaim - L.jv)
      { sv := L.sv, claim := L.claim, jv := L.jv + gain, jclaim := L.jclaim + (gain - r2) }

/-- `settle_conserves`: the statement is the signature below. -/
theorem settle_conserves (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000) :
    (settle hs g L V).sv + (settle hs g L V).jv = V := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have := sgOf_le (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv) -
        min (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv)) (L.jclaim - L.jv)) g hg
      omega

/-- `settle_sv_le_claim`: the statement is the signature below. -/
theorem settle_sv_le_claim (hs : Bool) (g : Nat) (L : Led) (V : Nat) (_hg : g ≤ 10000)
    (hinv : L.sv ≤ L.claim) :
    (settle hs g L V).sv ≤ (settle hs g L V).claim := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      omega

/-- `settle_jv_le_jclaim`: the statement is the signature below. -/
theorem settle_jv_le_jclaim (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000)
    (hinv : L.jv ≤ L.jclaim) :
    (settle hs g L V).jv ≤ (settle hs g L V).jclaim := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have := sgOf_le (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv) -
        min (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv)) (L.jclaim - L.jv)) g hg
      omega

/-- `settle_junior_first`: the statement is the signature below. -/
theorem settle_junior_first (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hlt : (settle hs g L V).sv < L.sv) :
    (settle hs g L V).jv = 0 := by
  unfold settle at *
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte] at hlt ⊢
    omega
  · simp only [h, ↓reduceIte] at hlt
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte] at hlt; omega
    · simp only [↓reduceIte] at hlt
      omega

/-- `settle_loss_within_junior`: the statement is the signature below. -/
theorem settle_loss_within_junior (hs : Bool) (g : Nat) (L : Led) (V : Nat)
    (hv : V ≤ L.sv + L.jv) (hl : L.sv + L.jv - V ≤ L.jv) :
    (settle hs g L V).sv = L.sv ∧ (settle hs g L V).claim = L.claim := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    constructor <;> first | omega | trivial
  · simp only [h, ↓reduceIte]
    have h0 : V - (L.sv + L.jv) = 0 := by omega
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; constructor <;> first | omega | trivial
    · simp only [↓reduceIte]
      simp [h0, sgOf]

/-- `settle_gain_monotone`: the statement is the signature below. -/
theorem settle_gain_monotone (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000)
    (hv : L.sv + L.jv ≤ V) :
    L.sv ≤ (settle hs g L V).sv ∧ L.jv ≤ (settle hs g L V).jv := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have := sgOf_le (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv) -
        min (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv)) (L.jclaim - L.jv)) g hg
      omega

/-- `settle_idem`: the statement is the signature below. -/
theorem settle_idem (hs : Bool) (g : Nat) (L : Led) :
    settle hs g L (L.sv + L.jv) = L := by
  unfold settle
  have h0 : ¬ (L.sv + L.jv < L.sv + L.jv) := Nat.lt_irrefl _
  simp only [h0, ↓reduceIte, Nat.sub_self]
  cases hs <;> simp [sgOf]

/-- `settle_round_trip_restores_junior`: the statement is the signature below. -/
theorem settle_round_trip_restores_junior (hs : Bool) (g : Nat) (L : Led) (d : Nat)
    (hc : L.sv = L.claim) (hj : L.jv = L.jclaim) (hd : d ≤ L.jv) :
    settle hs g (settle hs g L (L.sv + L.jv - d)) (L.sv + L.jv) = L := by
  have h1 : settle hs g L (L.sv + L.jv - d) = { sv := L.sv, claim := L.claim, jv := L.jv - d, jclaim := L.jclaim } := by
    unfold settle
    by_cases h : L.sv + L.jv - d < L.sv + L.jv
    · simp only [h, ↓reduceIte]
      have e1 : L.sv + L.jv - (L.sv + L.jv - d) = d := by omega
      simp only [e1]
      have e2 : min L.jv d = d := Nat.min_eq_right hd
      simp only [e2, Nat.sub_self, Nat.sub_zero]
    · have hd0 : d = 0 := by omega
      subst hd0
      simp only [Nat.sub_zero, Nat.sub_self]
      cases hs <;> simp [sgOf]
  rw [h1]
  unfold settle
  have hn : ¬ (L.sv + L.jv < L.sv + (L.jv - d)) := by omega
  simp only [hn, ↓reduceIte]
  have eg : L.sv + L.jv - (L.sv + (L.jv - d)) = d := by omega
  simp only [eg]
  cases hs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : min d (L.jclaim - (L.jv - d)) = d := Nat.min_eq_left (by omega)
    simp only [this, Nat.sub_self, Nat.add_zero]
    cases L; simp_all
  · simp only [↓reduceIte]
    have e0 : L.claim - L.sv = 0 := by omega
    simp only [e0, Nat.min_zero, Nat.sub_zero]
    have : min d (L.jclaim - (L.jv - d)) = d := Nat.min_eq_left (by omega)
    simp only [this, Nat.sub_self]
    cases L; simp_all [sgOf]

/-- Settle along a sequence of NAV observations (multi-op model: e.g. a run of charges and Syncs). -/
def settleSeq (hs : Bool) (g : Nat) : Led → List Nat → Led
  | L, [] => L
  | L, V :: Vs => settleSeq hs g (settle hs g L V) Vs

/-- `settleSeq_invariants`: the statement is the signature below. -/
theorem settleSeq_invariants (hs : Bool) (g : Nat) (hg : g ≤ 10000) :
    ∀ (Vs : List Nat) (L : Led), L.sv ≤ L.claim → L.jv ≤ L.jclaim →
      (settleSeq hs g L Vs).sv ≤ (settleSeq hs g L Vs).claim ∧
      (settleSeq hs g L Vs).jv ≤ (settleSeq hs g L Vs).jclaim ∧
      (∀ v, Vs.getLast? = some v → (settleSeq hs g L Vs).sv + (settleSeq hs g L Vs).jv = v)
  | [], L, h1, h2 => by simp [settleSeq, h1, h2]
  | V :: Vs, L, h1, h2 => by
    have a := settle_sv_le_claim hs g L V hg h1
    have b := settle_jv_le_jclaim hs g L V hg h2
    obtain ⟨i1, i2, i3⟩ := settleSeq_invariants hs g hg Vs (settle hs g L V) a b
    refine ⟨i1, i2, ?_⟩
    intro v hv
    cases Vs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hv
      simp only [settleSeq]
      exact settle_conserves hs g L V hg
    | cons W Ws =>
      simp only [settleSeq]
      apply i3
      simpa [List.getLast?_cons_cons] using hv

/-- `settleSeq_losses_within_junior`: the statement is the signature below. -/
theorem settleSeq_losses_within_junior (hs : Bool) (g : Nat) :
    ∀ (Vs : List Nat) (L : Led), (∀ v ∈ Vs, L.sv ≤ v) →
      (∀ (i : Nat) (h : i + 1 < Vs.length), Vs[i + 1] ≤ Vs[i]) →
      (∀ v ∈ Vs.head?, v ≤ L.sv + L.jv) →
      (settleSeq hs g L Vs).sv = L.sv ∧ (settleSeq hs g L Vs).claim = L.claim
  | [], L, _, _, _ => by simp [settleSeq]
  | V :: Vs, L, hall, hdec, hhead => by
    have hV : V ≤ L.sv + L.jv := hhead V (by simp)
    have hsv : L.sv ≤ V := hall V (by simp)
    obtain ⟨e1, e2⟩ := settle_loss_within_junior hs g L V hV (by omega)
    have hconsv : (settle hs g L V).sv + (settle hs g L V).jv = V := by
      unfold settle
      have : V < L.sv + L.jv ∨ V = L.sv + L.jv := by omega
      rcases this with h | h
      · simp only [h, ↓reduceIte]; omega
      · have hn : ¬ V < L.sv + L.jv := by omega
        simp only [hn, ↓reduceIte]
        have : V - (L.sv + L.jv) = 0 := by omega
        cases hs <;> simp [this, sgOf] <;> omega
    have ih := settleSeq_losses_within_junior hs g Vs (settle hs g L V)
      (by intro v hv; rw [e1]; exact hall v (by simp [hv]))
      (by intro i hi; have := hdec (i + 1) (by simp; omega); simpa using this)
      (by
        intro v hv
        cases Vs with
        | nil => simp at hv
        | cons W Ws =>
          simp at hv; subst hv
          have := hdec 0 (by simp)
          simp at this
          omega)
    simp only [settleSeq]
    rw [ih.1, ih.2, e1, e2]
    exact ⟨rfl, rfl⟩

/-! #### Senior share and exit math -/

/-- Senior shares minted for `credit` at class value `sv` over `SS` shares (round down: no dilution). -/
def seniorMint (SS sv credit : Nat) : Nat := credit * SS / sv
/-- Value redeemed by burning `x` of `SS` senior shares at class value `sv` (round down). -/
def seniorRedeem (x SS sv : Nat) : Nat := x * sv / SS
/-- Claim removed by burning `x` of `SS` shares. -/
def claimOut (x SS claim : Nat) : Nat := x * claim / SS

/-- `mint_no_dilution`: the statement is the signature below. -/
theorem mint_no_dilution (SS sv credit : Nat) :
    seniorMint SS sv credit * sv ≤ credit * SS := by
  unfold seniorMint
  exact Nat.div_mul_le_self (credit * SS) sv

/-- `redeem_le_sv`: the statement is the signature below. -/
theorem redeem_le_sv (x SS sv : Nat) (hx : x ≤ SS) (hSS : 0 < SS) : seniorRedeem x SS sv ≤ sv := by
  unfold seniorRedeem
  have h : x * sv ≤ SS * sv := Nat.mul_le_mul_right sv hx
  have := Nat.div_le_div_right (c := SS) h
  rwa [Nat.mul_div_cancel_left sv hSS] at this

/-- `exit_stayers_nondecreasing`: the statement is the signature below. -/
theorem exit_stayers_nondecreasing (x SS sv : Nat) (hx : x ≤ SS) (hSS : 0 < SS) :
    (sv - seniorRedeem x SS sv) * SS ≥ sv * (SS - x) := by
  unfold seniorRedeem
  have hle : x * sv / SS ≤ sv := by
    have h : x * sv ≤ SS * sv := Nat.mul_le_mul_right sv hx
    have := Nat.div_le_div_right (c := SS) h
    rwa [Nat.mul_div_cancel_left sv hSS] at this
  have hDm : x * sv / SS * SS ≤ x * sv := Nat.div_mul_le_self (x * sv) SS
  have h1 : (sv - x * sv / SS) * SS + x * sv / SS * SS = sv * SS := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have h2 : sv * (SS - x) + sv * x = sv * SS := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hx]
  have h3 : sv * x = x * sv := Nat.mul_comm sv x
  omega

/-- `exit_keeps_sv_le_claim`: the statement is the signature below. -/
theorem exit_keeps_sv_le_claim (x SS sv claim : Nat) (hx : x ≤ SS) (hSS : 0 < SS) (h : sv ≤ claim) :
    sv - seniorRedeem x SS sv ≤ claim - claimOut x SS claim := by
  unfold seniorRedeem claimOut
  obtain ⟨d, hd⟩ : ∃ d, claim = sv + d := ⟨claim - sv, by omega⟩
  subst hd
  have h1 : x * (sv + d) / SS ≤ x * sv / SS + d := by
    have hxd : x * d ≤ SS * d := Nat.mul_le_mul_right d hx
    have : x * (sv + d) ≤ x * sv + d * SS := by
      rw [Nat.mul_add]; rw [Nat.mul_comm d SS]; exact Nat.add_le_add_left hxd _
    calc x * (sv + d) / SS ≤ (x * sv + d * SS) / SS := Nat.div_le_div_right this
      _ = x * sv / SS + d := Nat.add_mul_div_right _ _ hSS
  omega

/-! #### Junior cushion ratio -/

/-- The cushion rule: `jv` is at least `minBps` basis points of the senior value. -/
def ratioOk (jv sv minBps : Nat) : Prop := sv * minBps ≤ jv * 10000

/-- `ratio_iff`: the statement is the signature below. -/
theorem ratio_iff (jv sv minBps : Nat) (hm : 0 < minBps) :
    ratioOk jv sv minBps ↔ sv ≤ jv * 10000 / minBps := by
  unfold ratioOk
  exact (Nat.le_div_iff_mul_le hm).symm

/-- `senior_cap`: the statement is the signature below. -/
theorem senior_cap (jv sv minBps : Nat) (hm : 0 < minBps) (h : ratioOk jv sv minBps) :
    sv ≤ jv * 10000 / minBps := (ratio_iff jv sv minBps hm).mp h

/-! #### v2 (council lean-buffertranche-r1): exit tickets that bind, capped exits, deposits with no open deficit -/

/-- A ticket requested at a slot that gives `unlock` may complete only in `[unlock, unlock + window]` (findings #1, #2) [CL-ticket-window]. -/
def ticketLive (unlock window slot : Nat) : Prop := unlock ≤ slot ∧ slot ≤ unlock + window

/-- `ticket_no_standing_option`: the statement is the signature below. -/
theorem ticket_no_standing_option (r D W s : Nat) (h : ticketLive (r + D) W s) : r + D ≤ s ∧ s - r ≤ D + W := by
  unfold ticketLive at h; omega

/-- `ticket_expired`: the statement is the signature below. -/
theorem ticket_expired (unlock W s : Nat) (h : unlock + W < s) : ¬ ticketLive unlock W s := by
  unfold ticketLive; omega

/-- Init floors: a real cushion, a delay, a window a quarter of the delay at most (v4: the junior has no ticket, see op 7). -/
def paramsOk (minBps exitDelay window : Nat) : Prop :=
  1000 ≤ minBps ∧ minBps ≤ 10000 ∧ 20 ≤ exitDelay ∧ 1 ≤ window ∧ 4 * window ≤ exitDelay

/-- `params_window_inside_delay`: the statement is the signature below. -/
theorem params_window_inside_delay (m e w : Nat) (h : paramsOk m e w) : 0 < m ∧ 0 < e ∧ 5 * w ≤ e + w := by
  unfold paramsOk at h; omega

/-- Senior exit (v2): pay the smaller of the live value and the value snapshotted at request (`cap`); the claim is cut pro rata and left at or above the value that stays (a capped exit leaves its surplus to the stayers). -/
def seniorExit (x SS sv claim cap : Nat) : Nat × Nat × Nat :=
  let out := min (x * sv / SS) cap
  let sv' := sv - out
  let claim' := max (claim - x * claim / SS) sv'
  (out, sv', claim')

/-- `senior_exit_capped`: the statement is the signature below. -/
theorem senior_exit_capped (x SS sv claim cap : Nat) (hx : x ≤ SS) (hSS : 0 < SS) :
    (seniorExit x SS sv claim cap).1 ≤ cap ∧ (seniorExit x SS sv claim cap).1 ≤ seniorRedeem x SS sv ∧
    (seniorExit x SS sv claim cap).1 + (seniorExit x SS sv claim cap).2.1 = sv ∧
    (seniorExit x SS sv claim cap).2.1 ≤ (seniorExit x SS sv claim cap).2.2 := by
  have hr := redeem_le_sv x SS sv hx hSS
  unfold seniorRedeem at hr
  unfold seniorExit seniorRedeem
  simp only
  refine ⟨Nat.min_le_right _ _, Nat.min_le_left _ _, ?_, Nat.le_max_right _ _⟩
  have : min (x * sv / SS) cap ≤ sv := Nat.le_trans (Nat.min_le_left _ _) hr
  omega

/-- `deposit_no_deficit`: the statement is the signature below. -/
theorem deposit_no_deficit (sv claim credit : Nat) (hinv : sv ≤ claim) (hno : claim ≤ sv) :
    claim + credit - (sv + credit) = 0 := by omega

/-- v7 deposit price guard (decision PROD-028, council r12 veto A5): the shares minted for `credit` are worth at least `credit * 9999 / 10000` at the pre-deposit price `sv / SS`. -/
def mintGuardOk (credit SS sv m : Nat) : Prop := credit * SS * 9999 ≤ m * sv * 10000

/-- Ceiling division, as `mulDiv64Ceil` computes it. -/
def ceilDiv (x d : Nat) : Nat := (x + d - 1) / d

/-- The two steps that `requirePriceGuard` evaluates, as a `Nat` statement: with `r = credit * SS % sv`, `qa = r / SS`, `ra = r % SS`. It says nothing about `UInt64`. -/
def mintGuardSplit (credit SS sv : Nat) : Prop :=
  (credit * SS % sv) / SS ≤ credit / 10000 ∧
  ceilDiv ((credit * SS % sv) % SS * 10000) SS ≤ credit - (credit * SS % sv) / SS * 10000

/-- `ceilDiv_le_iff`: the statement is the signature below. -/
theorem ceilDiv_le_iff (x d k : Nat) (hd : 0 < d) : ceilDiv x d ≤ k ↔ x ≤ k * d := by
  unfold ceilDiv
  have h := Nat.div_lt_iff_lt_mul (x := x + d - 1) (y := k + 1) (k := d) hd
  have e : (x + d - 1) / d ≤ k ↔ (x + d - 1) / d < k + 1 := by omega
  rw [e, h, Nat.add_mul, Nat.one_mul]
  omega

/-- `mint_guard_residue`: the statement is the signature below. -/
theorem mint_guard_residue (credit SS sv : Nat) :
    mintGuardOk credit SS sv (seniorMint SS sv credit) ↔ (credit * SS % sv) * 10000 ≤ credit * SS := by
  unfold mintGuardOk seniorMint
  have h1 := Nat.div_add_mod (credit * SS) sv
  have h2 : credit * SS / sv * sv = sv * (credit * SS / sv) := Nat.mul_comm _ _
  generalize credit * SS / sv = m at *
  generalize credit * SS % sv = r at *
  generalize credit * SS = a at *
  generalize m * sv = ms at *
  omega

/-- `split_aux`: the statement is the signature below. -/
theorem split_aux (credit SS P X : Nat) (hSS : 0 < SS) :
    P * SS + X ≤ credit * SS ↔ P ≤ credit ∧ X ≤ (credit - P) * SS := by
  constructor
  · intro h
    have hP : P ≤ credit := by
      refine Classical.byContradiction fun hc => ?_
      have : (credit + 1) * SS ≤ P * SS := Nat.mul_le_mul_right SS (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    obtain ⟨k, hk⟩ : ∃ k, credit = P + k := ⟨credit - P, by omega⟩
    subst hk
    refine ⟨hP, ?_⟩
    rw [Nat.add_mul] at h
    have : P + k - P = k := by omega
    rw [this]; omega
  · intro hh
    obtain ⟨hP, hX⟩ := hh
    obtain ⟨k, hk⟩ : ∃ k, credit = P + k := ⟨credit - P, by omega⟩
    subst hk
    have : P + k - P = k := by omega
    rw [this] at hX
    rw [Nat.add_mul]; omega

/-- `mint_guard_split_iff`: the statement is the signature below. -/
theorem mint_guard_split_iff (credit SS sv : Nat) (hSS : 0 < SS) :
    mintGuardOk credit SS sv (seniorMint SS sv credit) ↔ mintGuardSplit credit SS sv := by
  rw [mint_guard_residue credit SS sv]
  unfold mintGuardSplit
  have hr := Nat.div_add_mod (credit * SS % sv) SS
  have hra : (credit * SS % sv) % SS < SS := Nat.mod_lt _ hSS
  generalize credit * SS % sv = r at *
  generalize r / SS = qa at *
  generalize r % SS = ra at *
  rw [ceilDiv_le_iff _ _ _ hSS]
  have e1 : qa ≤ credit / 10000 ↔ qa * 10000 ≤ credit := by
    rw [Nat.le_div_iff_mul_le (by decide)]
  rw [e1]
  have e2 : r * 10000 = qa * 10000 * SS + ra * 10000 := by
    rw [← hr, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm SS (qa * 10000)]
  rw [e2]
  exact split_aux credit SS (qa * 10000) (ra * 10000) hSS

/-- `mint_guard_loss_bound`: the statement is the signature below. -/
theorem mint_guard_loss_bound (credit SS sv : Nat)
    (h : mintGuardOk credit SS sv (seniorMint SS sv credit)) :
    (credit * SS - seniorMint SS sv credit * sv) * 10000 ≤ credit * SS := by
  have hres := (mint_guard_residue credit SS sv).mp h
  have h1 := Nat.div_add_mod (credit * SS) sv
  unfold seniorMint
  have h2 : credit * SS / sv * sv = sv * (credit * SS / sv) := Nat.mul_comm _ _
  generalize credit * SS / sv = m at *
  generalize credit * SS % sv = r at *
  generalize credit * SS = a at *
  generalize m * sv = ms at *
  have : a - ms = r := by omega
  rw [this]; exact hres

/-- `mint_guard_value_loss`: the statement is the signature below. -/
theorem mint_guard_value_loss (credit SS sv : Nat) (hSS : 0 < SS)
    (h : mintGuardOk credit SS sv (seniorMint SS sv credit)) :
    credit ≤ seniorRedeem (seniorMint SS sv credit) SS sv + (credit + 9999) / 10000 := by
  have hb := mint_guard_loss_bound credit SS sv h
  have hmle : seniorMint SS sv credit * sv ≤ credit * SS := Nat.div_mul_le_self (credit * SS) sv
  unfold seniorRedeem
  generalize seniorMint SS sv credit = m at *
  have h1 : m * sv / SS * SS ≤ m * sv := Nat.div_mul_le_self _ _
  have h2 : m * sv < (m * sv / SS + 1) * SS := (Nat.div_lt_iff_lt_mul hSS).mp (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  have hK : credit ≤ (credit + 9999) / 10000 * 10000 := by omega
  generalize m * sv / SS = v at *
  generalize (credit + 9999) / 10000 = K at *
  refine Classical.byContradiction fun hc => ?_
  have h3 : (v + K + 1) * SS ≤ credit * SS := Nat.mul_le_mul_right SS (by omega)
  have h4 : credit * SS ≤ K * 10000 * SS := Nat.mul_le_mul_right SS hK
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h3
  rw [Nat.mul_assoc, Nat.mul_comm 10000 SS, ← Nat.mul_assoc] at h4
  generalize m * sv = ms at *
  generalize credit * SS = a at *
  generalize K * SS = ks at *
  generalize v * SS = vs at *
  omega

/-- `foreign_stakers_never_hurt`: the statement is the signature below. -/
theorem foreign_stakers_never_hurt (t n f B Bf c : Nat) (hn : 0 < n) (hp : Bf * n = f * B) (hc : c ≤ B) :
    t * (B - c) / n ≤ t * (B + Bf - c) / (n + f) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have key : (B - c) * (n + f) ≤ (B + Bf - c) * n := by
    have e1 : (B + Bf - c) * n = (B - c) * n + Bf * n := by
      rw [show B + Bf - c = (B - c) + Bf by omega, Nat.add_mul]
    rw [e1, hp, Nat.mul_add]
    have : (B - c) * f ≤ f * B := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left f (Nat.sub_le B c)
    omega
  calc t * (B - c) / n * (n + f) ≤ t * (B - c) * (n + f) / n := by
        rw [Nat.le_div_iff_mul_le hn, Nat.mul_assoc, Nat.mul_comm (n + f) n, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = t * ((B - c) * (n + f)) / n := by rw [Nat.mul_assoc]
    _ ≤ t * ((B + Bf - c) * n) / n := Nat.div_le_div_right (Nat.mul_le_mul_left t key)
    _ = t * (B + Bf - c) := by rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hn]

/-! #### v4 (council lean-buffertranche-r3): no pricing of uncharged losses; the junior is locked while a charge is possible

  v3 priced exits net of a "pending" loss that it estimated from a sweep of portfolios; r3 showed the estimate is wrong under cross-market capital and does not fit in one transaction (DESIGN.md §1). v4 does not price a loss that Core has not charged. Instead the
  junior release is gated (runtime gate `gateCode`, theorems `gate_*` below the constants; rule: docs/btranche-design.md section 7.1). What the gate keeps in place with a real staker in, and what it does not keep with no real staker in (the sequence is written out in the design record, section 3 (a), Soundness), is not restated here. The theorems here are facts about the ledger, with the
  charge `c` as the scenario (any later Core charge), not as a price input. Scope: these are Nat facts about the ledger, with
  `c` in tranche NAV atoms; the link from the gate to Core's charge paths is Core's own code (DESIGN.md §1) plus Toly's proof
  that every compiled Core op keeps RESOLVED absorbing (`MktBufStepLaw` first conjunct, discharged per op in
  `Verify/TypedCoreLiveOpsDischarge.lean`, `compiled_core_liveOps_discharge_ins_buf_laws` :2842 and `compiled_*_ins_buf_laws`). -/

/-- `settle_loss_eq`: the statement is the signature below. -/
theorem settle_loss_eq (hs : Bool) (g : Nat) (L : Led) (p : Nat) (hp : p ≤ L.sv + L.jv) :
    settle hs g L (L.sv + L.jv - p) =
      { sv := L.sv - (p - min L.jv p), claim := L.claim, jv := L.jv - min L.jv p, jclaim := L.jclaim } := by
  by_cases h0 : p = 0
  · subst h0
    have e : L.sv + L.jv - 0 = L.sv + L.jv := Nat.sub_zero _
    rw [e, settle_idem]
    cases L; simp
  · unfold settle
    have h : L.sv + L.jv - p < L.sv + L.jv := by omega
    simp only [h, ↓reduceIte]
    have e1 : L.sv + L.jv - (L.sv + L.jv - p) = p := by omega
    simp only [e1]

/-- `exit_before_charge_within_junior`: the statement is the signature below. -/
theorem exit_before_charge_within_junior (hs : Bool) (g : Nat) (L : Led) (c out : Nat) (hc : c ≤ L.jv) (_hout : out ≤ L.sv) :
    (settle hs g L (L.sv + L.jv - c)).sv = L.sv ∧
    (settle hs g ⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ (L.sv - out + L.jv - c)).sv = (settle hs g L (L.sv + L.jv - c)).sv - out ∧
    (settle hs g ⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ (L.sv - out + L.jv - c)).jv = (settle hs g L (L.sv + L.jv - c)).jv := by
  have h1 := settle_loss_eq hs g L c (by omega)
  have h2 := settle_loss_eq hs g ⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ c (by show c ≤ L.sv - out + L.jv; omega)
  have m1 : min L.jv c = c := Nat.min_eq_right hc
  simp only [m1] at h1 h2
  rw [h1, h2]
  exact ⟨by simp, by simp, rfl⟩

/-- `div_split_le`: the statement is the signature below. -/
theorem div_split_le (a b n : Nat) (hn : 0 < n) : (a + b) / n ≤ a / n + b / n + 1 := by
  have q1 := Nat.div_mul_le_self (a + b) n
  have q2 := Nat.lt_div_mul_add (a := a) hn
  have q3 := Nat.lt_div_mul_add (a := b) hn
  have key : (a + b) / n * n < (a / n + b / n + 2) * n := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right key
  omega

/-- `exit_before_charge_bound`: the statement is the signature below. -/
theorem exit_before_charge_bound (hs : Bool) (g : Nat) (L : Led) (c x SS : Nat) (hSS : 0 < SS) (hx : x ≤ SS)
    (hj : L.jv < c) (hc : c ≤ L.sv + L.jv) :
    (settle hs g L (L.sv + L.jv - c)).sv = L.sv - (c - L.jv) ∧
    (settle hs g ⟨L.sv - x * L.sv / SS, L.claim, L.jv, L.jclaim⟩ (L.sv - x * L.sv / SS + L.jv - c)).sv =
      L.sv - x * L.sv / SS - (c - L.jv) ∧
    x * (L.sv - (c - L.jv)) / SS ≤ x * L.sv / SS ∧
    x * L.sv / SS - x * (L.sv - (c - L.jv)) / SS ≤ x * (c - L.jv) / SS + 1 := by
  have hr : x * L.sv / SS ≤ L.sv := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right _ hx
  have h1 := settle_loss_eq hs g L c hc
  have m1 : min L.jv c = L.jv := Nat.min_eq_left (Nat.le_of_lt hj)
  simp only [m1] at h1
  rw [h1]
  refine ⟨rfl, ?_, Nat.div_le_div_right (Nat.mul_le_mul_left x (Nat.sub_le _ _)), ?_⟩
  · generalize x * L.sv / SS = o at hr ⊢
    have harg : L.sv - o + L.jv - c = (L.sv - o + L.jv) - min c (L.sv - o + L.jv) := by omega
    rw [harg]
    have h2 := settle_loss_eq hs g ⟨L.sv - o, L.claim, L.jv, L.jclaim⟩ (min c (L.sv - o + L.jv))
      (by show min c (L.sv - o + L.jv) ≤ L.sv - o + L.jv; omega)
    simp only at h2
    rw [h2]
    simp only [Nat.min_def]
    (repeat' split) <;> omega
  · have he : c - L.jv ≤ L.sv := by omega
    have hsplit : x * L.sv = x * (L.sv - (c - L.jv)) + x * (c - L.jv) := by
      rw [← Nat.mul_add]; congr 1; omega
    have := div_split_le (x * (L.sv - (c - L.jv))) (x * (c - L.jv)) SS hSS
    rw [← hsplit] at this
    generalize x * L.sv / SS = A at this ⊢
    generalize x * (L.sv - (c - L.jv)) / SS = B at this ⊢
    generalize x * (c - L.jv) / SS = C at this ⊢
    omega

/-- v6 (council lean-buffertranche-r5 #2): a `JuniorNotice` posted at slot `r` matures at `r + 2*exitDelay + 2*exitWindow`, so a
    staker may react at ANY slot of the `exitDelay + exitWindow` slots after the notice and still have its WHOLE ticket window
    before the notice can be used. -/
def noticeUnlock (r D W : Nat) : Nat := r + 2 * D + 2 * W

/-- v6: a matured notice is usable only for `exitDelay + exitWindow` slots (then it expires; a new notice waits again). -/
def noticeUsable (unlock D W s : Nat) : Prop := unlock ≤ s ∧ s ≤ unlock + (D + W)

/-- `notice_reaction_window`: the statement is the signature below. -/
theorem notice_reaction_window (r D W k : Nat) (hk : k < D + W) :
    ∀ s, ticketLive (r + k + D) W s → s < noticeUnlock r D W := by
  intro s hs; unfold ticketLive at hs; unfold noticeUnlock; omega

/-- `notice_use_bounded`: the statement is the signature below. -/
theorem notice_use_bounded (r D W s : Nat) (h : noticeUsable (noticeUnlock r D W) D W s) :
    r + 2 * D + 2 * W ≤ s ∧ s ≤ r + 3 * D + 3 * W := by
  unfold noticeUsable noticeUnlock at h; omega

/-- The junior a staker deposit is checked against (v5/v6 `juniorKept`): `jv` minus the announced release. -/
def keptOf (jv jp : Nat) : Nat := jv - jp

/-- `release_keeps_kept`: the statement is the signature below. -/
theorem release_keeps_kept (jv jp a : Nat) (ha : a ≤ jp) :
    keptOf (jv - a) (jp - a) = keptOf jv jp := by
  unfold keptOf; omega

/-- v6: the deposit rule (`requireNoLiveRelease`): a senior deposit at slot `s` needs no announced release usable at `s`. -/
def depositAllowed (jp unlock D W s : Nat) : Prop := ¬ (0 < jp ∧ 0 < unlock ∧ noticeUsable unlock D W s)

/-- `no_deposit_while_usable`: the statement is the signature below. -/
theorem no_deposit_while_usable (jp unlock D W s a : Nat) (ha : 0 < a) (hjp : a ≤ jp) (hu : 0 < unlock)
    (hrel : noticeUsable unlock D W s) : ¬ depositAllowed jp unlock D W s := by
  unfold depositAllowed; intro h; exact h ⟨by omega, hu, hrel⟩

/-- Junior deposit (v3, council r2 #2): the credit first fills the open junior deficit, `jclaim' = max(jclaim, jv + credit)`. -/
def juniorDeposit (L : Led) (credit : Nat) : Led :=
  { L with jv := L.jv + credit, jclaim := max L.jclaim (L.jv + credit) }

/-- `junior_deposit_no_pump`: the statement is the signature below. -/
theorem junior_deposit_no_pump (L : Led) (credit : Nat) :
    (juniorDeposit L credit).jclaim - (juniorDeposit L credit).jv = L.jclaim - L.jv - credit ∧
    (juniorDeposit L credit).jv ≤ (juniorDeposit L credit).jclaim := by
  unfold juniorDeposit; simp only
  constructor <;> first | omega | trivial

/-- Senior exit cap (v3, council r2 #6): the cap is the claim share at request, so restoring a loss the leaver's shares carried is
    paid to the leaver, while a gain above the claim at request stays with the stayers [CL-claim-cap]. -/
def claimCap (x SS claim : Nat) : Nat := x * claim / SS

/-- `claim_cap_keeps_restoration`: the statement is the signature below. -/
theorem claim_cap_keeps_restoration (x SS sv claim : Nat) (h : sv ≤ claim) :
    seniorRedeem x SS sv ≤ claimCap x SS claim ∧ (sv = claim → claimCap x SS claim = seniorRedeem x SS sv) := by
  unfold seniorRedeem claimCap
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_left x h), fun e => by rw [e]⟩

/-! ### Constants, error band 1060-1079, events 141-149 (specs/README.md) -/

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_BCFG : UInt32 := 0x46435442 -- "BTCF"
def MAGIC_BREC : UInt32 := 0x52525442 -- "BTRR"
def TAG_BTRN   : UInt32 := 0x6e727462 -- "btrn"
def MAGIC_PLMR : UInt32 := 0x524D4C50 -- "PLMR": the launcher's MarketRecord (Launcher.lean RecOff.magic)
def DEAD_SHARES : UInt64 := 1_000     -- first senior deposit locks these (as IM:149); they bound the first-deposit inflation only, later deposits: `requirePriceGuard`
def MAX_DELAY : UInt64 := 1_512_000
-- v2 Init floors (council lean-buffertranche-r1 #1; model `paramsOk`)
def MIN_JUNIOR_BPS : UInt64 := 1_000  -- the creator's cushion is at least 10% of the senior value
def MIN_EXIT_DELAY : UInt64 := 20     -- slots; and 1 <= exitWindow, 4 * exitWindow <= exitDelay
def MAGIC_BPIN : UInt32 := 0x4E495042 -- "BPIN": the program-id pins singleton
def TAG_BPIN   : UInt32 := 0x6e707462 -- "btpn"
/-- Rent-exempt minimum for the 104 B pins account: (128 + 104) * 3480 * 2 (CFG_RENT style of PositionCustody). -/
def PINS_RENT : UInt64 := 1_614_720
/-- `BPFLoaderUpgradeab1e11111111111111111111111` as 4 LE `UInt64` words (copy of PositionCustody). -/
def LOADER_UP_W0 : UInt64 := 0xb0a1884e91f6a802
def LOADER_UP_W1 : UInt64 := 0x2bae63f73e1510e2
def LOADER_UP_W2 : UInt64 := 0xd224c1163db9c200
def LOADER_UP_W3 : UInt64 := 0x00008004107a53c0

def EVT_INIT       : UInt64 := 141
def EVT_DEP_SENIOR : UInt64 := 142
def EVT_DEP_JUNIOR : UInt64 := 143
def EVT_SYNC       : UInt64 := 144
def EVT_REQ        : UInt64 := 145
def EVT_EXIT       : UInt64 := 146
def EVT_JR_REQ     : UInt64 := 147 -- v5: JuniorNotice (v4: retired)
def EVT_JR_EXIT    : UInt64 := 148
def EVT_CANCEL     : UInt64 := 149
-- v2: event 149 is also used for InitPins (tag 2 in the second word); the 141-149 band is full

namespace BErr
  def progMismatch   : UInt64 := 1060 -- percProg / imProg / launcher pins
  def pinMismatch    : UInt64 := 1061 -- an account differs from the one pinned in cfg
  def badPda         : UInt64 := 1062 -- tranchePda is not PDA["btrn", cfg, bump] (or signs at top level)
  def badStaging     : UInt64 := 1063 -- staging token account not fresh/ours/clean
  def badImReceipt   : UInt64 := 1064 -- IM receipt not fresh / not ours
  def badPool        : UInt64 := 1065 -- IM pool is not the market's kind-1 bufferAuth with cooldown 0 and delay 0
  def badRecord      : UInt64 := 1066 -- launcher record missing / not verified / other market
  def notJuniorOwner : UInt64 := 1067 -- junior must be the launcher record's creator
  def badParams      : UInt64 := 1068
  def ratioBreached  : UInt64 := 1069 -- the creator's cushion would fall below juniorMinBps
  def notOwner       : UInt64 := 1070 -- receipt owner / junior owner mismatch
  def timerActive    : UInt64 := 1071 -- exit ticket not matured
  def exitPending    : UInt64 := 1072 -- one pending exit per receipt
  def nothingPending : UInt64 := 1073
  def belowMin       : UInt64 := 1074 -- amount < minDeposit, or credit 0
  def wipedOut       : UInt64 := 1075 -- senior class value is 0 while shares exist: no new senior deposits
  def insufficient   : UInt64 := 1076
  def dustExit       : UInt64 := 1077 -- payout below one IM pool share
  def birthMismatch  : UInt64 := 1078 -- read-back after a CPI disagrees / ledger invariant broken
  def minSharesNotMet : UInt64 := 1079
  -- v2 (band extension 1080-1089, council lean-buffertranche-r1)
  def ticketExpired  : UInt64 := 1080 -- exit ticket past unlock + exitWindow: request again
  def deficitOpen    : UInt64 := 1081 -- senior deposit while the senior class has an open deficit (claim > sv)
  def notUpgradeAuth : UInt64 := 1082 -- InitPins not signed by this program's upgrade authority
  def badPins        : UInt64 := 1083 -- pins account missing / not ours / not initialised / not the canonical PDA (v3)
  -- v3 (council lean-buffertranche-r2)
  def sweepIncomplete : UInt64 := 1084 -- the trailing portfolios do not hold ALL of the market's open legs (Market.activeLegs)
  def lossPending    : UInt64 := 1085 -- senior deposit while a pending (uncharged) loss reaches into the senior class
  def staleOracle    : UInt64 := 1086 -- exit completion while the ACTIVE market's oracle is stale (StartWindDown is permissionless)
  def badPortfolio   : UInt64 := 1087 -- a trailing account is not a Core portfolio of this dex (or is a duplicate)
  -- v4 (council lean-buffertranche-r3): 1084-1087 are retired (no sweep, no oracle gate); v5 reuses 1084 and 1085 (below)
  def juniorLocked   : UInt64 := 1088 -- junior withdrawal while Core can still charge the buffer (open positions, not resolved)
  def seniorLocked   : UInt64 := 1089 -- v4 strict mode only; v5: retired (no strict mode, no path raises it)
  -- v5 (council lean-buffertranche-r4), reusing two retired v3 codes
  def noticeRequired : UInt64 := 1084 -- junior release on a market that is not FINAL: no matured, unexpired JuniorNotice covers it
  def juniorBelowMin : UInt64 := 1085 -- senior deposit: the junior left is below the depositor's `minJunior` (v6: mandatory)
  def releaseWindow  : UInt64 := 1086 -- v6: senior deposit while an announced junior release is usable (retired v3 code reused)
  -- v7 (council lean-buffertranche-r12 veto A5, decision PROD-028)
  def priceGuard     : UInt64 := 1090 -- senior deposit: the minted shares are worth more than 1 bp less than the credit (share price too high for this amount)
end BErr

/-! ### Exact byte offsets: `TrancheCfg` (480 B), `TrancheReceipt` (104 B), `Pins` (104 B); v2 appended fields -/

namespace CfgOff
  def size          : UInt64 := 480
  def magic         : UInt64 := 0   -- u32 "BTCF"
  def bump          : UInt64 := 4   -- u8 (PDA bump)
  def version       : UInt64 := 5   -- u8 (v6: 6, v7: 7)
  def percProg      : UInt64 := 8
  def imProg        : UInt64 := 40
  def pool          : UInt64 := 72
  def mkt           : UInt64 := 104
  def dex           : UInt64 := 136
  def mint          : UInt64 := 168
  def juniorOwner   : UInt64 := 200
  def launcherProg  : UInt64 := 232
  def mrec          : UInt64 := 264
  def staging       : UInt64 := 296
  def imReceipt     : UInt64 := 328
  def seniorGainBps : UInt64 := 360
  def juniorMinBps  : UInt64 := 368
  def exitDelay     : UInt64 := 376
  def exitMode      : UInt64 := 384 -- v4 (was juniorDelay); v5: 0 (Init refuses another value; strict mode removed)
  def minDeposit    : UInt64 := 392
  def sv            : UInt64 := 400 -- senior class value (tokens)
  def claim         : UInt64 := 408 -- senior claim (restore target), sv <= claim
  def jv            : UInt64 := 416 -- junior value
  def seniorShares  : UInt64 := 424 -- includes DEAD_SHARES once seeded
  def jPending      : UInt64 := 432 -- v5: junior amount announced by `JuniorNotice` (op 8) for a flat-market release
  def jUnlock       : UInt64 := 440 -- slot from which that notice may be used (v6: notice + 2*exitDelay + 2*exitWindow; usable up to
                                      -- jUnlock + exitDelay + exitWindow, then expired)
  def lastSync      : UInt64 := 448 -- slot
  -- v2
  def exitWindow    : UInt64 := 456 -- slots a matured ticket stays completable (senior and junior)
  def jclaim        : UInt64 := 464 -- junior restore target, jv <= jclaim
  def jReqSlot      : UInt64 := 472 -- v5: slot of the last `JuniorNotice` (informational)
end CfgOff

namespace RecOff
  def size      : UInt64 := 104
  def magic     : UInt64 := 0   -- u32 "BTRR" ("DEAD" once closed)
  def cfg       : UInt64 := 8
  def owner     : UInt64 := 40
  def shares    : UInt64 := 72  -- senior tranche shares
  def pending   : UInt64 := 80  -- shares in the exit ticket (not burned: still exposed)
  def unlock    : UInt64 := 88  -- slot the ticket matures
  def capVal    : UInt64 := 96  -- v2: claim share of the pending shares at request (the exit pays at most that share) [CL-exit-capped]
end RecOff

namespace PinsOff
  def size         : UInt64 := 104
  def magic        : UInt64 := 0   -- u32 "BPIN"
  def bump         : UInt64 := 4   -- u8
  def percProg     : UInt64 := 8   -- Toly's Core on this cluster
  def imProg       : UInt64 := 40  -- Toly's InsuranceModule on this cluster
  def launcherProg : UInt64 := 72  -- our Launcher on this cluster
end PinsOff

-- Launcher `MarketRecord` fields read here (Launcher.lean RecOff v3): verified u8@5, market@40, creator@72, size 256.
namespace LrecOff
  def minSize  : UInt64 := 208
  def verified : UInt64 := 5
  def oracleClass : UInt64 := 6  -- u8 (Launcher RecOff.oracleClass: 0 = OracleAdapter, 1 = FeedRelay)
  def market   : UInt64 := 40
  def creator  : UInt64 := 72
end LrecOff

theorem tranche_layout_sizes_valid :
    CfgOff.jReqSlot + 8 = CfgOff.size ∧ CfgOff.size % 8 == 0 ∧ CfgOff.lastSync + 8 = CfgOff.exitWindow ∧
    RecOff.capVal + 8 = RecOff.size ∧ RecOff.size % 8 == 0 ∧ RecOff.unlock + 8 = RecOff.capVal ∧
    PinsOff.launcherProg + 32 = PinsOff.size ∧ PinsOff.size % 8 == 0 ∧
    CfgOff.percProg + 32 = CfgOff.imProg ∧ CfgOff.imReceipt + 32 = CfgOff.seniorGainBps ∧
    CfgOff.minDeposit + 8 = CfgOff.sv ∧ CfgOff.jUnlock + 8 = CfgOff.lastSync ∧
    RecOff.owner + 32 = RecOff.shares := by
  decide

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Seeds `["btrn", cfgKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array (shape of `Launcher.writeSplitSeeds`). -/
def writeTrSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_BTRN
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr` (copy of `Launcher.verifyPda3`). -/
@[noinline] def verifyPda3 (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr)
    (err : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) err

/-- `acc`'s key equals the key stored in cfg at `off`. -/
@[noinline] def pin (acc : AccountView) (cData : Ptr) (off : UInt64) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr acc) (cData + off)) err

@[noinline] def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_BCFG) PErr.invalidMagic

@[noinline] def checkPda (cfg tranchePda : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner tranchePda)) BErr.badPda
  verifyPda3 TAG_BTRN (AccountView.keyPtr cfg) (← loadU8 (AccountView.dataPtr cfg) CfgOff.bump) progId
    (AccountView.keyPtr tranchePda) BErr.badPda

@[noinline] def checkRecv (rec cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr rec) RecOff.magic) == MAGIC_BREC) PErr.invalidMagic
  requireKeyEq (AccountView.dataPtr rec + RecOff.cfg) (AccountView.keyPtr cfg) BErr.pinMismatch

/-- Live NAV of the tranche's IM position: `floor(receiptShares * Market.buffer / pool.totalShares)`.
    0 if the receipt is not yet initialised, or the market account is not a live Core market of the pool's id
    (the IM rule, IM:703-711: worthless shares can be burnt). -/
@[noinline] def liveNav (cfg pool imRec mkt : AccountView) : SolanaM UInt64 := do
  let pData := AccountView.dataPtr pool; let rData := AccountView.dataPtr imRec
  if (← loadU32 rData 0) != InsuranceModule.MAGIC_INS_RECPT then return 0
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr imRec) (AccountView.ownerPtr pool)) BErr.badImReceipt
  requireKeyEq (rData + InsuranceModule.InsRecOff.pool) (AccountView.keyPtr pool) BErr.pinMismatch
  verifyPda3 TAG_BTRN (AccountView.keyPtr cfg) (← loadU8 (AccountView.dataPtr cfg) CfgOff.bump) (AccountView.ownerPtr cfg) (rData + InsuranceModule.InsRecOff.owner) BErr.pinMismatch
  let recSh ← loadU64 rData InsuranceModule.InsRecOff.shares; let totSh ← loadU64 pData InsuranceModule.InsPoolOff.totalShares; let mData := AccountView.dataPtr mkt
  if recSh == 0 || totSh == 0 then return 0
  -- SIMD-0460 / direct mapping: a load past the market's data_len faults (no zero padding), and Lean runs every `(← …)` of a
  -- condition before testing it. So owner and size are tested first, and the market is read when it is full size.
  -- A closed (deleted) market has data_len 0: it reads as not live (NAV 0), it does not abort the instruction.
  if (← pubkeyEq (AccountView.ownerPtr mkt) (pData + InsuranceModule.InsPoolOff.percolatorProg)) &&
     (← AccountView.dataLen mkt) >= MktOff.size then
    if (← loadU32 mData MktOff.magic) == MAGIC_MARKET &&
       (← loadU64 mData MktOff.marketId) == (← loadU64 pData InsuranceModule.InsPoolOff.marketId) then
      mulDiv64 recSh (← loadU64 mData MktOff.buffer) totSh
    else return 0
  else return 0

/-- The loss branch of `settle` over `UInt64`, used verbatim by `applySettle`: the loss part comes out of `jv` before `sv`. -/
def lossSplitU (sv jv v : UInt64) : UInt64 × UInt64 :=
  let loss := sv + jv - v
  let dj := if jv <= loss then jv else loss
  (sv - (loss - dj), jv - dj)

/-- `lossSplitU_refines`: the statement is the signature below. -/
theorem lossSplitU_refines (hs : Bool) (g : Nat) (sv jv v : UInt64) (claim jclaim : Nat)
    (hno : sv.toNat + jv.toNat < 2 ^ 64) (hlt : v.toNat < sv.toNat + jv.toNat) :
    (lossSplitU sv jv v).1.toNat = (settle hs g ⟨sv.toNat, claim, jv.toNat, jclaim⟩ v.toNat).sv ∧
    (lossSplitU sv jv v).2.toNat = (settle hs g ⟨sv.toNat, claim, jv.toNat, jclaim⟩ v.toNat).jv := by
  have hadd : (sv + jv).toNat = sv.toNat + jv.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  have hvle : v ≤ sv + jv := by
    rw [UInt64.le_iff_toNat_le, hadd]; omega
  have hloss : (sv + jv - v).toNat = sv.toNat + jv.toNat - v.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hvle, hadd]
  unfold lossSplitU settle
  simp only [show v.toNat < sv.toNat + jv.toNat from hlt, ↓reduceIte]
  by_cases hj : jv ≤ sv + jv - v
  · have hjn : jv.toNat ≤ sv.toNat + jv.toNat - v.toNat := by rw [← hloss]; exact UInt64.le_iff_toNat_le.mp hj
    simp only [hj, ↓reduceIte]
    have h1 : jv ≤ sv + jv - v := hj
    have hsub : jv.toNat ≤ (sv + jv - v).toNat := UInt64.le_iff_toNat_le.mp h1
    have hle2 : sv + jv - v - jv ≤ sv := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1, hloss]; omega
    rw [UInt64.toNat_sub_of_le _ _ hle2, UInt64.toNat_sub_of_le _ _ h1, hloss, UInt64.toNat_sub_of_le _ _ (UInt64.le_refl jv)]
    refine ⟨?_, ?_⟩ <;> omega
  · have hjn : ¬ jv.toNat ≤ sv.toNat + jv.toNat - v.toNat := by
      rw [← hloss]; exact fun h => hj (UInt64.le_iff_toNat_le.mpr h)
    simp only [hj, ↓reduceIte]
    have hlj : sv + jv - v ≤ jv := by
      rw [UInt64.le_iff_toNat_le, hloss]; omega
    have hz : sv + jv - v - (sv + jv - v) = 0 := UInt64.sub_self _
    rw [hz, UInt64.toNat_sub_of_le _ _ hlj, hloss]
    simp only [UInt64.sub_zero]
    refine ⟨?_, ?_⟩ <;> omega

/-- The gain branch of `settle` over `UInt64` (v5, council r4 O8), first half: the remainder left after the senior and junior
    deficits are restored (0 when no real senior exists: then the gain goes to the junior). -/
def gainRemU (hasSenior : Bool) (sv claim jv jclaim gain : UInt64) : UInt64 :=
  if hasSenior then
    let jdef := if jclaim > jv then jclaim - jv else 0
    let deficit := if claim > sv then claim - sv else 0
    let r1 := if gain <= deficit then gain else deficit
    let rem1 := gain - r1
    let r2 := if rem1 <= jdef then rem1 else jdef
    rem1 - r2
  else 0

/-- The gain branch of `settle` over `UInt64`, second half, used verbatim by `applySettle`: the new `(sv, claim, jv, jclaim)` given
    the senior part `sg` of the remainder (`applySettle` computes `sg = rem * seniorGainBps / 10000` with the exact `mulDiv64`).
    Theorem `BufferTrancheRefine.gainSplitU_refines`: equal to the Nat model `settle` whenever the restore targets do not wrap. -/
-- repin: @[inline] (attribute change) so lean-svm's strict replay joins its returns inside applySettle ("resume location")
@[inline] def gainSplitU (hasSenior : Bool) (sv claim jv jclaim gain sg : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let jdef := if jclaim > jv then jclaim - jv else 0
  if hasSenior then
    let deficit := if claim > sv then claim - sv else 0
    let r1 := if gain <= deficit then gain else deficit
    let rem1 := gain - r1
    let r2 := if rem1 <= jdef then rem1 else jdef
    let rem := rem1 - r2
    (sv + r1 + sg, claim + sg, jv + r2 + (rem - sg), jclaim + (rem - sg))
  else
    let r2 := if gain <= jdef then gain else jdef
    (sv, claim, jv + gain, jclaim + (gain - r2))

/-- Runtime mirror of `settle` (the proven model above). `hasSenior` = real senior shares exist (`seniorShares > DEAD_SHARES`,
    council r1 #7: once every staker has left, gains no longer accrue to the dead shares). Gain order: senior deficit, junior
    deficit (`jclaim - jv`), then the `seniorGainBps` split. -/
@[noinline] def applySettle (cData : Ptr) (v : UInt64) : SolanaM Unit := do
  let sv ← loadU64 cData CfgOff.sv
  let claim ← loadU64 cData CfgOff.claim
  let jv ← loadU64 cData CfgOff.jv
  let jclaim ← loadU64 cData CfgOff.jclaim
  let tot ← checkedAdd64 sv jv
  if v < tot then
    let (sv', jv') := lossSplitU sv jv v   -- theorem `lossSplitU_refines`
    storeU64 cData CfgOff.jv jv'
    storeU64 cData CfgOff.sv sv'
  else
    let gain := v - tot
    let hs := (← loadU64 cData CfgOff.seniorShares) > DEAD_SHARES
    let sg ← mulDiv64 (gainRemU hs sv claim jv jclaim gain) (← loadU64 cData CfgOff.seniorGainBps) BPS_DEN
    let (sv', claim', jv', jclaim') := gainSplitU hs sv claim jv jclaim gain sg   -- theorem `gainSplitU_refines`
    -- `sv' + jv' = v` cannot wrap; the restore targets only grow, so a wrap shows as a decrease
    SolanaM.require (claim' >= claim && jclaim' >= jclaim) Err.arithmeticOverflow
    storeU64 cData CfgOff.sv sv'
    storeU64 cData CfgOff.claim claim'
    storeU64 cData CfgOff.jv jv'
    storeU64 cData CfgOff.jclaim jclaim'

/-- Read live NAV, settle the ledger to it, stamp the slot. Returns the NAV. -/
@[noinline] def syncNow (cData : Ptr) (cfg pool imRec mkt : AccountView) : SolanaM UInt64 := do
  let v ← liveNav cfg pool imRec mkt
  applySettle cData v
  storeU64 cData CfgOff.lastSync (← getSlot)
  return v

/-! #### v4: the market gate (council lean-buffertranche-r3; DESIGN.md §1)

  Core charges `Market.buffer` in `Liquidate` mode 0 (ACTIVE, `Core/TradeAndLiqOps.lean:203,220`) and `ClearDeadLeg`
  (ACTIVE or WINDDOWN, `:391-392,403`; Core code read); `RESOLVED` needs `oiLong = oiShort = rawBasisLong = rawBasisShort = activeLegs = 0`
  (`Core/SimpleOps.lean:294-297`) and is absorbing (Toly's `MktBufStepLaw` first conjunct, proven per compiled op in
  `Verify/TypedCoreLiveOpsDischarge.lean`, e.g. `compiled_core_liveOps_discharge_ins_buf_laws` :2842).
  So with O(1) reads of the pinned market: `final` (RESOLVED, or the market is not the pool's live Core market: IM then pays 0)
  means Core has no path that charges the buffer again (Core code read); `flat` (the same five counters at zero) means no charge is possible until a
  new leg opens (at `entryK = kSide`, `Kernels.lean:866-871`; Core code read). Otherwise a loss may exist on chain that Core has not charged. -/

def GATE_OPEN  : UInt8 := 0  -- open positions, not resolved: a charge is possible
def GATE_FLAT  : UInt8 := 1  -- live market with no open position
-- repin: @[noinline] (attribute change, the constant is still 2): otherwise LCNF shares the literal with `gateCode`'s `STATUS_RESOLVED` (2)
-- compare and lean-svm stores that cross-block register as `marketGate`'s result, which drops the result's 8-bit fact
@[noinline] def GATE_FINAL : UInt8 := 2  -- RESOLVED, or no longer the pool's live Core market

/-- The gate decision as a pure function of the reads (used verbatim by `marketGate`; theorems `gate_*`; `gate_nonzero_no_open_position`: an answer other than OPEN means not live, RESOLVED, or all five counters 0) [CL-gate]. -/
-- repin: @[inline] (attribute change): outlined, its UInt8 result had no 8-bit mask fact, so the gate compares downstream
-- (`juniorGateChk`, `handleJuniorWithdraw`) were rejected by lean-svm's strict replay
@[inline] def gateCode (live : Bool) (status : UInt8) (oiL oiS rbL rbS act : UInt64) : UInt8 :=
  if !live || status == STATUS_RESOLVED then GATE_FINAL
  else if oiL == 0 && oiS == 0 && rbL == 0 && rbS == 0 && act == 0 then GATE_FLAT
  else GATE_OPEN

/-- `gate_open_iff`: the statement is the signature below. -/
theorem gate_open_iff (st : UInt8) (oiL oiS rbL rbS act : UInt64) :
    gateCode true st oiL oiS rbL rbS act = GATE_OPEN ↔
      st ≠ STATUS_RESOLVED ∧ ¬(oiL = 0 ∧ oiS = 0 ∧ rbL = 0 ∧ rbS = 0 ∧ act = 0) := by
  unfold gateCode GATE_OPEN GATE_FLAT GATE_FINAL
  by_cases hs : st = STATUS_RESOLVED
  · subst hs; simp
  · by_cases hz : oiL = 0 ∧ oiS = 0 ∧ rbL = 0 ∧ rbS = 0 ∧ act = 0
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hz; subst h1 h2 h3 h4 h5; simp [hs]
    · have hb : (oiL == 0 && oiS == 0 && rbL == 0 && rbS == 0 && act == 0) = false := by
        cases h1 : (oiL == 0) <;> cases h2 : (oiS == 0) <;> cases h3 : (rbL == 0) <;> cases h4 : (rbS == 0) <;>
          cases h5 : (act == 0) <;> simp_all
      simp [hs, hb, hz]

/-- `gate_nonzero_no_open_position`: the statement is the signature below. -/
theorem gate_nonzero_no_open_position (live : Bool) (st : UInt8) (oiL oiS rbL rbS act : UInt64)
    (h : gateCode live st oiL oiS rbL rbS act ≠ GATE_OPEN) :
    live = false ∨ st = STATUS_RESOLVED ∨ (oiL = 0 ∧ oiS = 0 ∧ rbL = 0 ∧ rbS = 0 ∧ act = 0) := by
  cases live
  · exact Or.inl rfl
  · by_cases hs : st = STATUS_RESOLVED
    · exact Or.inr (Or.inl hs)
    · refine Or.inr (Or.inr ?_)
      exact Classical.byContradiction fun hz => h ((gate_open_iff st oiL oiS rbL rbS act).mpr ⟨hs, hz⟩)

/-- `gate_final_only`: the statement is the signature below. -/
theorem gate_final_only (live : Bool) (st : UInt8) (oiL oiS rbL rbS act : UInt64)
    (h : gateCode live st oiL oiS rbL rbS act = GATE_FINAL) : live = false ∨ st = STATUS_RESOLVED := by
  unfold gateCode GATE_OPEN GATE_FLAT GATE_FINAL at *
  cases live <;> by_cases hs : st = STATUS_RESOLVED <;> simp_all <;>
    (split at h <;> simp_all)

/-- Read the pinned market (same liveness test as `liveNav` and IM:703-711) and classify it with `gateCode`. Pure: no writes. -/
@[noinline] def marketGate (pool mkt : AccountView) : SolanaM UInt8 := do
  let pData := AccountView.dataPtr pool
  let mData := AccountView.dataPtr mkt
  -- SIMD-0460: owner and size first, market loads on a full-size account (see `liveNav`). A closed market answers FINAL.
  if (← pubkeyEq (AccountView.ownerPtr mkt) (pData + InsuranceModule.InsPoolOff.percolatorProg)) &&
     (← AccountView.dataLen mkt) >= MktOff.size then
    if (← loadU32 mData MktOff.magic) == MAGIC_MARKET &&
       (← loadU64 mData MktOff.marketId) == (← loadU64 pData InsuranceModule.InsPoolOff.marketId) then
      return gateCode true (← loadU8 mData MktOff.status) (← loadU64 mData MktOff.oiLong) (← loadU64 mData MktOff.oiShort)
        (← loadU64 mData MktOff.rawBasisLong) (← loadU64 mData MktOff.rawBasisShort) (← loadU64 mData MktOff.activeLegs)
    else return gateCode false 0 0 0 0 0 0
  else return gateCode false 0 0 0 0 0 0

/-- Cushion rule at the runtime: `sv' <= floor(jv * 10000 / minBps)` (`ratio_iff`). v2: `minBps >= MIN_JUNIOR_BPS` at Init,
    so the `minBps = 0` skip below is unreachable for a v2 cfg. -/
@[noinline] def requireRatio (jv svAfter minBps : UInt64) : SolanaM Unit := do
  if minBps > 0 then
    SolanaM.require (svAfter <= (← mulDiv64 jv 10_000 minBps)) BErr.ratioBreached

/-- v5: the junior that stays once the announced release (`jPending`) has left: `jv - min(jPending, jv)`. -/
@[noinline] def juniorKept (cData : Ptr) : SolanaM UInt64 := do
  let jv ← loadU64 cData CfgOff.jv
  let jp ← loadU64 cData CfgOff.jPending
  return (if jp >= jv then 0 else jv - jp)

/-- v6 (council lean-buffertranche-r5 VETO + #2; model `noticeUsable`, `release_keeps_kept`): a junior release of `amount` on a market
    that is not FINAL needs a notice covering it (`amount <= jPending`) that has matured (`now >= jUnlock`) and has not expired
    (`now <= jUnlock + exitDelay + exitWindow`); else 1084. The cfg fields are read first; only the clock read follows. -/
@[noinline] def requireNotice (cData : Ptr) (amount : UInt64) : SolanaM Unit := do
  let jp ← loadU64 cData CfgOff.jPending
  let ju ← loadU64 cData CfgOff.jUnlock
  let d  ← loadU64 cData CfgOff.exitDelay
  let w  ← loadU64 cData CfgOff.exitWindow
  SolanaM.require (amount <= jp && ju > 0) BErr.noticeRequired
  let now ← getSlot
  SolanaM.require (now >= ju && now - ju <= d + w) BErr.noticeRequired

/-- v6 (attacker review of v6, F1; model `depositAllowed`, `no_deposit_while_usable`): no senior deposit while an announced junior
    release is usable (`jPending > 0`, `jUnlock <= now <= jUnlock + exitDelay + exitWindow`); else 1086. Otherwise, with no real
    staker in, the creator could pull the announced part just before a first deposit lands, ahead of a visible uncharged loss. -/
@[noinline] def requireNoLiveRelease (cData : Ptr) : SolanaM Unit := do
  let jp ← loadU64 cData CfgOff.jPending
  let ju ← loadU64 cData CfgOff.jUnlock
  let d  ← loadU64 cData CfgOff.exitDelay
  let w  ← loadU64 cData CfgOff.exitWindow
  if jp > 0 && ju > 0 then
    let now ← getSlot
    SolanaM.require (!(now >= ju && now - ju <= d + w)) BErr.releaseWindow

/-- A ticket that matured at `unlock` may complete only up to `unlock + exitWindow` (model `ticketLive`, council r1 #1/#2) [CL-ticket-window]. -/
@[noinline] def requireTicketLive (cData : Ptr) (unlock : UInt64) : SolanaM Unit := do
  let now ← getSlot
  SolanaM.require (now >= unlock) BErr.timerActive
  SolanaM.require (now <= (← checkedAdd64 unlock (← loadU64 cData CfgOff.exitWindow))) BErr.ticketExpired

/-- An existing ticket blocks a new request unless it has expired (then the new request replaces it). -/
@[noinline] def requireNoLiveTicket (cData : Ptr) (pending unlock : UInt64) : SolanaM Unit := do
  if pending != 0 then
    SolanaM.require ((← getSlot) > (← checkedAdd64 unlock (← loadU64 cData CfgOff.exitWindow))) BErr.exitPending

/-- The four LE words at `k` are `BPFLoaderUpgradeab1e11111111111111111111111`. -/
def keyIsUpgradeableLoader (k : Ptr) : SolanaM Bool := do
  return (← loadU64 k 0) == LOADER_UP_W0 && (← loadU64 k 8) == LOADER_UP_W1 &&
         (← loadU64 k 16) == LOADER_UP_W2 && (← loadU64 k 24) == LOADER_UP_W3

/-- The 32 bytes at `p` (4-aligned) equal the key at `q` (8 `u32` loads; copy of PositionCustody.key4Eq). -/
def key4Eq (p q : Ptr) : SolanaM Bool := do
  if (← loadU32 p 0)  != (← loadU32 q 0)  then return false
  if (← loadU32 p 4)  != (← loadU32 q 4)  then return false
  if (← loadU32 p 8)  != (← loadU32 q 8)  then return false
  if (← loadU32 p 12) != (← loadU32 q 12) then return false
  if (← loadU32 p 16) != (← loadU32 q 16) then return false
  if (← loadU32 p 20) != (← loadU32 q 20) then return false
  if (← loadU32 p 24) != (← loadU32 q 24) then return false
  return (← loadU32 p 28) == (← loadU32 q 28)

/-- The 32 bytes at an UNALIGNED `p` equal the key at `q`. -/
-- repin: lean-svm's strict replay rejects the memcpy-to-stack + pubkeyEq form; the same 32-byte comparison as byte loads
-- (no alignment needed, no memory written; early exit as `key4Eq`). Same rewrite as PositionCustody's `keyAtEq` (M6b).
@[noinline] def keyAtEq (p q : Ptr) : SolanaM Bool := do
  if (← loadU8 p 0) != (← loadU8 q 0) then return false
  if (← loadU8 p 1) != (← loadU8 q 1) then return false
  if (← loadU8 p 2) != (← loadU8 q 2) then return false
  if (← loadU8 p 3) != (← loadU8 q 3) then return false
  if (← loadU8 p 4) != (← loadU8 q 4) then return false
  if (← loadU8 p 5) != (← loadU8 q 5) then return false
  if (← loadU8 p 6) != (← loadU8 q 6) then return false
  if (← loadU8 p 7) != (← loadU8 q 7) then return false
  if (← loadU8 p 8) != (← loadU8 q 8) then return false
  if (← loadU8 p 9) != (← loadU8 q 9) then return false
  if (← loadU8 p 10) != (← loadU8 q 10) then return false
  if (← loadU8 p 11) != (← loadU8 q 11) then return false
  if (← loadU8 p 12) != (← loadU8 q 12) then return false
  if (← loadU8 p 13) != (← loadU8 q 13) then return false
  if (← loadU8 p 14) != (← loadU8 q 14) then return false
  if (← loadU8 p 15) != (← loadU8 q 15) then return false
  if (← loadU8 p 16) != (← loadU8 q 16) then return false
  if (← loadU8 p 17) != (← loadU8 q 17) then return false
  if (← loadU8 p 18) != (← loadU8 q 18) then return false
  if (← loadU8 p 19) != (← loadU8 q 19) then return false
  if (← loadU8 p 20) != (← loadU8 q 20) then return false
  if (← loadU8 p 21) != (← loadU8 q 21) then return false
  if (← loadU8 p 22) != (← loadU8 q 22) then return false
  if (← loadU8 p 23) != (← loadU8 q 23) then return false
  if (← loadU8 p 24) != (← loadU8 q 24) then return false
  if (← loadU8 p 25) != (← loadU8 q 25) then return false
  if (← loadU8 p 26) != (← loadU8 q 26) then return false
  if (← loadU8 p 27) != (← loadU8 q 27) then return false
  if (← loadU8 p 28) != (← loadU8 q 28) then return false
  if (← loadU8 p 29) != (← loadU8 q 29) then return false
  if (← loadU8 p 30) != (← loadU8 q 30) then return false
  return (← loadU8 p 31) == (← loadU8 q 31)

/-- v3 (council r2 #5): the pins account is the PDA of `["btpn"]` with the CANONICAL bump (the first valid bump from 255 down, the
    `sol_try_find_program_address` search; PositionCustody v3 `requireCanonicalCfg`), so there is exactly one pins address per
    tranche program and the upgrade authority cannot mint a second one over other ids. Returns that bump. -/
-- repin: returns the canonical bump widened to UInt64 (was `SolanaM UInt8`, same byte): a UInt8 leaving a fallible helper has no
-- 8-bit mask fact, so lean-svm's strict replay rejected `bump == (← requireCanonicalPins ..)` in InitPins
@[noinline] def requireCanonicalPins (pins : AccountView) (progId : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 72
  let seedsArr := buf + 8
  let addrOut  := buf + 24
  let bumpOut  := buf + 56
  storeU32 buf 0 TAG_BPIN
  storeU64 seedsArr 0 buf
  storeU64 seedsArr 8 4
  let rc ← tryFindProgramAddress seedsArr 1 progId addrOut bumpOut
  SolanaM.require (rc == 0) BErr.badPins
  SolanaM.require (← pubkeyEq addrOut (AccountView.keyPtr pins)) BErr.badPins
  return (← loadU8 bumpOut 0).toUInt64 -- repin: was `loadU8 bumpOut 0`

/-- v6 r12 (council lean-buffertranche-r6 #1, lane lean-launcher-fix12): `pool` must be the CANONICAL kind-1 buffer pool PDA of the
    market address, `find_program_address(["buf_pool", mkt, cooldown_le8 = 0], imProg)` (IM's seeds with cooldown 0 and delay 0,
    IM:276-289; InitTranche already requires both 0). IM's `InitPool` takes the bump from instruction data (IM:421, :459), so a market
    re-created at the same address can get a SECOND pool at a lower bump that names the new marketId. Only one address per market is
    accepted here. Refused `badPool`. -/
@[noinline] def requireCanonicalBufPool (mktKeyPtr imProgPtr poolKeyPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 112
  let seedsArr := buf + 16
  let addrOut  := buf + 64
  let bumpOut  := buf + 96
  storeU64 buf 0 InsuranceModule.TAG_BUF_POOL
  storeU64 buf 8 0
  storeU64 seedsArr 0 buf;         storeU64 seedsArr 8 8
  storeU64 seedsArr 16 mktKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (buf + 8);  storeU64 seedsArr 40 8
  let rc ← tryFindProgramAddress seedsArr 3 imProgPtr addrOut bumpOut
  SolanaM.require (rc == 0) BErr.badPool
  SolanaM.require (← pubkeyEq addrOut poolKeyPtr) BErr.badPool

/-- The initialised pins singleton (owned by this program, 104 B, magic "BPIN"; only `InitPins` writes it, and only the
    upgrade authority can run that). `percProg`, `imProg`, `lProg` must be the pinned ids (council r1 #4); v3: at the canonical address. -/
@[noinline] def checkPins (pins percProg imProg lProg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) BErr.badPins
  let _ ← requireCanonicalPins pins progId
  SolanaM.require ((← AccountView.dataLen pins) == PinsOff.size) BErr.badPins
  let d := AccountView.dataPtr pins
  SolanaM.require ((← loadU32 d PinsOff.magic) == MAGIC_BPIN) BErr.badPins
  requireKeyEq (d + PinsOff.percProg) (AccountView.keyPtr percProg) BErr.progMismatch
  requireKeyEq (d + PinsOff.imProg) (AccountView.keyPtr imProg) BErr.progMismatch
  requireKeyEq (d + PinsOff.launcherProg) (AccountView.keyPtr lProg) BErr.progMismatch

/-- Seeds `["btpn", bump]` in `sbuf` (48 B): returns the 1-entry signer array (PositionCustody.writeCfgSeeds shape). -/
def writePinsSeeds (sbuf : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 40
  storeU32 sbuf 0 TAG_BPIN
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 (sbuf + 4); storeU64 seedsArr 24 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 2
  return signersArr

/-- System `Allocate` (opcode 8) of the pins PDA, signed by `["btpn", bump]`. -/
@[noinline] def cpiAllocPins (sysProg pins : AccountView) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 184
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  storeU32 data 0 8
  storeU64 data 4 PinsOff.size
  writeMeta metas pins 1 1
  writeAccountInfo infos pins
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let signersArr ← writePinsSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- System `Assign` (opcode 1) of the pins PDA to this program, signed by `["btpn", bump]`. -/
@[noinline] def cpiAssignPins (sysProg pins : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 208
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  storeU32 data 0 1
  pubkeyCopy (data + 4) progId
  writeMeta metas pins 1 1
  writeAccountInfo infos pins
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let signersArr ← writePinsSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### CPIs (one `@[noinline]` function per call, as in `Launcher.lean`) -/

/-! Account array `accs` (8 B per slot, filled by the handler; Toly's `accs7Ptr` pattern, CPI.lean `cpiExecTransferChecked`):
    0 cfg, 1 staging, 2 tranchePda, 3 imRec, 4 pool, 5 dex, 6 mkt, 7 mint, 8 dexVault, 9 tokProg, 10 imProg, 11 percProg,
    12 payTok (deposit: the payer's source token account; exit: the payee's destination), 13 owner (used by deposits). -/

/-- Outlined 10-account PDA-signed CPI into Toly's InsuranceModule `Deposit` (op 1):
    `[pool(w), imRec(w,s?), tranchePda(s), dex(w), mkt(w), staging(w), mint, dexVault(w), tokProg, percProg]`. -/
@[noinline] def cpiImDeposit (accs : Ptr) (amount : UInt64) (bump : UInt8) : SolanaM Unit := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let imProg     ← loadU64 accs 80
  let percProg   ← loadU64 accs 88
  let buf ← stackAlloc 848
  let metas := buf + 40
  let infos := buf + 200
  let data  := buf + 760
  let sbuf  := buf + 776
  let rsig : UInt8 := if (← AccountView.isSigner imRec) then 1 else 0
  storeU8  data 0 1
  storeU64 data 1 amount
  writeMeta metas         pool       1 0
  writeMeta (metas + 16)  imRec      1 rsig
  writeMeta (metas + 32)  tranchePda 0 1
  writeMeta (metas + 48)  dex        1 0
  writeMeta (metas + 64)  mkt        1 0
  writeMeta (metas + 80)  staging    1 0
  writeMeta (metas + 96)  mint       0 0
  writeMeta (metas + 112) dexVault   1 0
  writeMeta (metas + 128) tokProg    0 0
  writeMeta (metas + 144) percProg   0 0
  writeAccountInfo infos          pool
  writeAccountInfo (infos + 56)   imRec
  writeAccountInfo (infos + 112)  tranchePda
  writeAccountInfo (infos + 168)  dex
  writeAccountInfo (infos + 224)  mkt
  writeAccountInfo (infos + 280)  staging
  writeAccountInfo (infos + 336)  mint
  writeAccountInfo (infos + 392)  dexVault
  writeAccountInfo (infos + 448)  tokProg
  writeAccountInfo (infos + 504)  percProg
  writeInstruction buf (AccountView.keyPtr imProg) metas 10 data 9
  let signersArr ← writeTrSeeds sbuf (AccountView.keyPtr cfg) bump
  let rc ← sysInvokeSignedC buf infos 10 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 10-account PDA-signed CPI into IM `Withdraw` (op 2): burns `burn` shares of the tranche's receipt and pays
    the cash to the staging account:
    `[pool(w), imRec(w), tranchePda(s), dex(w), mkt(w), staging(w), mint, dexVault(w), tokProg, percProg]`. -/
@[noinline] def cpiImWithdraw (accs : Ptr) (burn : UInt64) (bump : UInt8) : SolanaM Unit := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let imProg     ← loadU64 accs 80
  let percProg   ← loadU64 accs 88
  let buf ← stackAlloc 848
  let metas := buf + 40
  let infos := buf + 200
  let data  := buf + 760
  let sbuf  := buf + 776
  storeU8  data 0 2
  storeU64 data 1 burn
  writeMeta metas         pool       1 0
  writeMeta (metas + 16)  imRec      1 0
  writeMeta (metas + 32)  tranchePda 0 1
  writeMeta (metas + 48)  dex        1 0
  writeMeta (metas + 64)  mkt        1 0
  writeMeta (metas + 80)  staging    1 0
  writeMeta (metas + 96)  mint       0 0
  writeMeta (metas + 112) dexVault   1 0
  writeMeta (metas + 128) tokProg    0 0
  writeMeta (metas + 144) percProg   0 0
  writeAccountInfo infos          pool
  writeAccountInfo (infos + 56)   imRec
  writeAccountInfo (infos + 112)  tranchePda
  writeAccountInfo (infos + 168)  dex
  writeAccountInfo (infos + 224)  mkt
  writeAccountInfo (infos + 280)  staging
  writeAccountInfo (infos + 336)  mint
  writeAccountInfo (infos + 392)  dexVault
  writeAccountInfo (infos + 448)  tokProg
  writeAccountInfo (infos + 504)  percProg
  writeInstruction buf (AccountView.keyPtr imProg) metas 10 data 9
  let signersArr ← writeTrSeeds sbuf (AccountView.keyPtr cfg) bump
  let rc ← sysInvokeSignedC buf infos 10 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Shared checks and flows -/

/-- Bind every account an IM-touching op uses to the cfg pins (accounts in the `accs` array, see above). -/
@[noinline] def checkIm (accs : Ptr) (progId : Ptr) : SolanaM Unit := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let tokProg    ← loadU64 accs 72
  let imProg     ← loadU64 accs 80
  let percProg   ← loadU64 accs 88
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  pin percProg cData CfgOff.percProg BErr.progMismatch
  pin imProg cData CfgOff.imProg BErr.progMismatch
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  pin dex cData CfgOff.dex BErr.pinMismatch
  pin mint cData CfgOff.mint BErr.pinMismatch
  pin staging cData CfgOff.staging BErr.pinMismatch
  pin imRec cData CfgOff.imReceipt BErr.pinMismatch
  checkPda cfg tranchePda progId
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable imRec) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable staging) Err.invalidAccountData

/-- Pull `amount` from the payer's token account into the staging account, deposit it into the IM pool as the tranche, and
    return the MEASURED credit `V1 - V0` (what the tranche position is really worth more, not the nominal amount). -/
@[noinline] def depositIm (accs : Ptr) (amount : UInt64) : SolanaM UInt64 := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let srcTok     ← loadU64 accs 96
  let owner      ← loadU64 accs 104
  let cData := AccountView.dataPtr cfg; SolanaM.require ((← AccountView.lamports imRec) != 0) Err.accountNotRentExempt
  SolanaM.require (amount >= (← loadU64 cData CfgOff.minDeposit)) BErr.belowMin
  SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable dexVault) Err.invalidAccountData
  let v0 ← syncNow cData cfg pool imRec mkt
  let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
  tokenTransferChecked tokProg srcTok mint staging owner amount dec
  cpiImDeposit accs amount (← loadU8 cData CfgOff.bump)
  -- IM must now hold a receipt that is the tranche's
  let rData := AccountView.dataPtr imRec
  SolanaM.require ((← loadU32 rData 0) == InsuranceModule.MAGIC_INS_RECPT) BErr.birthMismatch
  requireKeyEq (rData + InsuranceModule.InsRecOff.owner) (AccountView.keyPtr tranchePda) BErr.birthMismatch
  requireKeyEq (rData + InsuranceModule.InsRecOff.pool) (AccountView.keyPtr pool) BErr.birthMismatch
  let v1 ← liveNav cfg pool imRec mkt
  let credit ← checkedSub64 v1 v0 BErr.birthMismatch
  SolanaM.require (credit > 0) BErr.belowMin
  return credit

/-- Burn the IM shares worth `outVal` and pay what IM actually paid to the payee account. IM rounds the payout down, so the
    user may get less than `outVal`, by less than the value of one IM pool share plus 1 atom (`buffer / totalShares + 1`; the difference stays in the pool for the others). Returns the cash paid. -/
@[noinline] def exitIm (accs : Ptr) (outVal : UInt64) : SolanaM UInt64 := do
  if outVal == 0 then return 0
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let destTok    ← loadU64 accs 96
  SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable dexVault) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  let totSh ← loadU64 (AccountView.dataPtr pool) InsuranceModule.InsPoolOff.totalShares
  let buffer ← loadU64 (AccountView.dataPtr mkt) MktOff.buffer
  let ims ← mulDiv64 outVal totSh buffer
  SolanaM.require (ims > 0) BErr.dustExit
  SolanaM.require (ims <= (← loadU64 (AccountView.dataPtr imRec) InsuranceModule.InsRecOff.shares)) BErr.insufficient
  let bump ← loadU8 cData CfgOff.bump
  let before ← loadU64 (AccountView.dataPtr staging) 64
  cpiImWithdraw accs ims bump
  let after ← loadU64 (AccountView.dataPtr staging) 64
  let paid ← checkedSub64 after before BErr.birthMismatch
  if paid > 0 then
    let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
    tokenTransferCheckedSigned tokProg staging mint destTok tranchePda paid dec TAG_BTRN
      (AccountView.keyPtr cfg) bump
  return paid

/-! ### Instructions -/

/-- Init parameter checks (v2 floors, model `paramsOk`; v5: `exitMode = 0` is required, council r4 veto: the v4 strict mode let an open position owned by someone else keep staker exits refused for as long as it stayed open). Reads only the instruction data. -/
@[noinline] def checkInitParams (p : Ptr) : SolanaM Unit := do
  let gainBps  ← loadU64 p 8
  let minBps   ← loadU64 p 16
  let exitDly  ← loadU64 p 24
  let exitMode ← loadU64 p 32
  let minDep   ← loadU64 p 40
  let window   ← loadU64 p 48
  SolanaM.require (exitMode == 0) BErr.badParams
  SolanaM.require (gainBps <= BPS_DEN && minBps <= BPS_DEN && exitDly <= MAX_DELAY && minDep >= 1) BErr.badParams
  SolanaM.require (minBps >= MIN_JUNIOR_BPS && exitDly >= MIN_EXIT_DELAY && window >= 1 &&
    window <= (exitDly >>> 2)) BErr.badParams
def requireFunded (a : AccountView) : SolanaM Unit := do SolanaM.require ((← AccountView.lamports a) != 0) Err.accountNotRentExempt
/-- Op 0 (`InitTranche`): bind a tranche to ONE launcher market, its IM kind-1 buffer pool, and its creator.
    Accounts (14): `0. cfg (W,S)` fresh 480 B owned by this program, `1. percProg`, `2. imProg`, `3. pool` (IM kind-1 pool,
    cooldown 0, delay 0, the market's bufferAuth), `4. mkt`, `5. dex`, `6. mint`, `7. launcherProg`,
    `8. mrec` (the launcher MarketRecord: verified, this market), `9. juniorOwner (S)` (== record.creator),
    `10. staging (W)` token account of the mint owned by tranchePda, `11. imReceipt (W,S)` fresh 136 B owned by imProg,
    `12. tranchePda` (`["btrn", cfg, bump]`), `13. tokProg`, `14. pins` (v2: the program-id pins singleton; `percProg`, `imProg`
    and `launcherProg` must be the pinned ids, council r1 #4), v6 r8 (council lean-launcher-r8 #3): `15. launcherCfg` (record.cfg),
    `16. oracleCfg` (record.adapterCfg), `17. leg0` (adapter base feed or relay source), `18. leg1` (adapter quote feed, only when the
    adapter has one): the launcher's `verifiedNow` (live Core state AND the mark within 2% of the oracle's live price) must hold.
    Ix data (56 B): `[0, bump, pad×6, seniorGainBps, juniorMinBps, exitDelay, exitMode, minDeposit, exitWindow]` (u64 each).
    Floors (model `paramsOk`, council r1 #1): `juniorMinBps >= 1000`, `exitDelay >= 20`, `1 <= exitWindow <= exitDelay / 4`;
    v5: `exitMode` must be 0 (`checkInitParams`, theorem `BufferTrancheVerify.init_exit_mode_live`). -/
@[noinline] def handleInit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 18 && ix.len >= 56) Err.invalidInstructionData -- v6 r8: + launcher cfg, oracle cfg, leg 0 [, leg 1]
  checkInitParams ix.ptr
  let percProg   ← AccountView.nextCursor cfg
  let imProg     ← AccountView.nextCursor percProg
  let pool       ← AccountView.nextCursor imProg
  let mkt        ← AccountView.nextCursor pool
  let dex        ← AccountView.nextCursor mkt
  let mint       ← AccountView.nextCursor dex
  let lProg      ← AccountView.nextCursor mint
  let mrec       ← AccountView.nextCursor lProg
  let jOwner     ← AccountView.nextCursor mrec
  let staging    ← AccountView.nextCursor jOwner
  let imRec      ← AccountView.nextCursor staging
  let tranchePda ← AccountView.nextCursor imRec
  let tokProg    ← AccountView.nextCursor tranchePda
  let pins       ← AccountView.nextCursor tokProg
  -- v6 r8 (council lean-launcher-r8 #3): the record's launcher cfg, its pinned oracle cfg and live leg account(s), for `verifiedNow`
  let lcfg       ← AccountView.nextCursor pins
  let oc         ← AccountView.nextCursor lcfg
  let f0         ← AccountView.nextCursor oc
  let f1         ← if n >= 19 then AccountView.nextCursor f0 else pure f0
  requireNonDup cfg; requireNonDup percProg; requireNonDup imProg; requireNonDup pool; requireNonDup mkt
  requireNonDup dex; requireNonDup mint; requireNonDup lProg; requireNonDup mrec; requireNonDup jOwner
  requireNonDup staging; requireNonDup imRec; requireNonDup tranchePda; requireNonDup tokProg; requireNonDup pins
  -- v6 r9 (council lean-launcher-r9 #5): the launcher's verify accounts 15-18 too, as Launcher Op 9 does
  requireNonDup lcfg; requireNonDup oc; requireNonDup f0
  if n >= 19 then requireNonDup f1
  -- cfg: fresh, program-owned, signs its own init
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  requireFunded cfg; SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  -- params
  let gainBps  ← loadU64 ix.ptr 8
  let minBps   ← loadU64 ix.ptr 16
  let exitDly  ← loadU64 ix.ptr 24
  let minDep   ← loadU64 ix.ptr 40
  let window   ← loadU64 ix.ptr 48
  -- the canonical Core / IM / launcher of this cluster (pinned once by the upgrade authority)
  checkPins pins percProg imProg lProg progId
  -- Core: genuine Dex + Market, same dex, mint == the Dex quote mint, percProg is not this program
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) BErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (mData + MktOff.dex) (AccountView.keyPtr dex) PErr.dexMismatch
  requireKeyEq (AccountView.dataPtr dex + DexOff.quoteMint) (AccountView.keyPtr mint) PErr.dexMismatch
  -- the IM kind-1 pool of this market, instant (cooldown 0, delay 0), and it is the market's bufferAuth
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) (AccountView.keyPtr imProg)) BErr.badPool
  SolanaM.require ((← AccountView.dataLen pool) == InsuranceModule.InsPoolOff.size) BErr.badPool
  let pData := AccountView.dataPtr pool
  SolanaM.require ((← loadU32 pData InsuranceModule.InsPoolOff.magic) == InsuranceModule.MAGIC_INS_POOL) BErr.badPool
  SolanaM.require ((← loadU8 pData InsuranceModule.InsPoolOff.poolKind) == 1) BErr.badPool
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.cooldownSlots) == 0) BErr.badPool
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.withdrawDelaySlots) == 0) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.percolatorProg) (AccountView.keyPtr percProg) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.dex) (AccountView.keyPtr dex) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.market) (AccountView.keyPtr mkt) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.quoteMint) (AccountView.keyPtr mint) BErr.badPool
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.marketId) == (← loadU64 mData MktOff.marketId)) BErr.badPool
  requireKeyEq (mData + MktOff.bufferAuth) (AccountView.keyPtr pool) BErr.badPool
  -- the creator: the verified launcher record of THIS market names `jOwner` as creator, and jOwner signs
  SolanaM.require (← AccountView.isSigner jOwner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mrec) (AccountView.keyPtr lProg)) BErr.badRecord
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr lProg) progId)) BErr.progMismatch
  SolanaM.require ((← AccountView.dataLen mrec) >= LrecOff.minSize) BErr.badRecord
  let lData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU32 lData 0) == MAGIC_PLMR) BErr.badRecord
  SolanaM.require ((← loadU8 lData LrecOff.verified) != 0) BErr.badRecord
  -- v6 r8 (council lean-launcher-r8 #3): the record's `verified` byte is not trusted alone: the launcher's own whole rule NOW
  -- (`Launcher.verifiedNow`: `markLiveU` of the Core market AND the mark within 2% of the price the pinned oracle reads now, `markBandU`)
  requireKeyEq (lData + LrecOff.market) (AccountView.keyPtr mkt) BErr.badRecord
  SolanaM.require (← Companions.Launcher.verifiedNow (AccountView.keyPtr lProg) lcfg lData mData oc f0 f1 (n >= 19)) BErr.badRecord
  -- v6 r12 (council lean-buffertranche-r6 #1): `verifiedNow` (launcher r12) binds the record to the market INSTANCE (dex, marketId,
  -- oracleAuth = the record's oracle PDA, `Launcher.instanceBound`); the pool must also be the market address's canonical buffer pool
  requireCanonicalBufPool (AccountView.keyPtr mkt) (AccountView.keyPtr imProg) (AccountView.keyPtr pool)
  requireKeyEq (lData + LrecOff.creator) (AccountView.keyPtr jOwner) BErr.notJuniorOwner
  -- tranche PDA + staging token account
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (!(← AccountView.isSigner tranchePda)) BErr.badPda
  verifyPda3 TAG_BTRN (AccountView.keyPtr cfg) bump progId (AccountView.keyPtr tranchePda) BErr.badPda
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr staging) (AccountView.keyPtr tokProg)) BErr.badStaging
  SolanaM.require ((← AccountView.dataLen staging) >= 165) BErr.badStaging
  let tData := AccountView.dataPtr staging
  requireKeyEq tData (AccountView.keyPtr mint) BErr.badStaging
  requireKeyEq (tData + 32) (AccountView.keyPtr tranchePda) BErr.badStaging
  SolanaM.require ((← loadU64 tData 64) == 0 && (← loadU8 tData 108) == 1) BErr.badStaging
  SolanaM.require ((← loadU32 tData 72) == 0 && (← loadU32 tData 129) == 0) BErr.badStaging -- no delegate, no close authority
  -- the tranche's one IM receipt: fresh, IM-owned, signs (IM requires the fresh receipt to sign its first deposit)
  SolanaM.require (← AccountView.isSigner imRec) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable imRec) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr imRec) (AccountView.keyPtr imProg)) BErr.badImReceipt
  SolanaM.require ((← AccountView.dataLen imRec) == InsuranceModule.InsRecOff.size) BErr.badImReceipt
  SolanaM.require ((← loadU32 (AccountView.dataPtr imRec) 0) == 0) BErr.badImReceipt

  requireFunded imRec; requireFunded pool; requireFunded mkt; requireFunded mrec; let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_BCFG
  storeU8  cData CfgOff.bump bump
  storeU8  cData CfgOff.version 7
  pubkeyCopy (cData + CfgOff.percProg)     (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.imProg)       (AccountView.keyPtr imProg)
  pubkeyCopy (cData + CfgOff.pool)         (AccountView.keyPtr pool)
  pubkeyCopy (cData + CfgOff.mkt)          (AccountView.keyPtr mkt)
  pubkeyCopy (cData + CfgOff.dex)          (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.mint)         (AccountView.keyPtr mint)
  pubkeyCopy (cData + CfgOff.juniorOwner)  (AccountView.keyPtr jOwner)
  pubkeyCopy (cData + CfgOff.launcherProg) (AccountView.keyPtr lProg)
  pubkeyCopy (cData + CfgOff.mrec)         (AccountView.keyPtr mrec)
  pubkeyCopy (cData + CfgOff.staging)      (AccountView.keyPtr staging)
  pubkeyCopy (cData + CfgOff.imReceipt)    (AccountView.keyPtr imRec)
  storeU64 cData CfgOff.seniorGainBps gainBps
  storeU64 cData CfgOff.juniorMinBps minBps
  storeU64 cData CfgOff.exitDelay exitDly
  storeU64 cData CfgOff.exitMode 0
  storeU64 cData CfgOff.minDeposit minDep
  storeU64 cData CfgOff.exitWindow window
  storeU64 cData CfgOff.lastSync (← getSlot)
  log64 EVT_INIT (← loadU64 mData MktOff.marketId) gainBps minBps exitDly

/-- Op 3 (`Sync`): permissionless. Re-settle the ledger to the live NAV (loss: `jv` before `sv`; gain: deficit, then split).
    Accounts (4): `0. cfg (W)`, `1. imRec`, `2. pool`, `3. mkt`. Ix data: `[3]`. -/
@[noinline] def handleSync (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let imRec ← AccountView.nextCursor cfg
  let pool  ← AccountView.nextCursor imRec
  let mkt   ← AccountView.nextCursor pool
  requireNonDup cfg; requireNonDup imRec; requireNonDup pool; requireNonDup mkt
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  pin imRec cData CfgOff.imReceipt BErr.pinMismatch
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  let v ← syncNow cData cfg pool imRec mkt
  log64 EVT_SYNC v (← loadU64 cData CfgOff.sv) (← loadU64 cData CfgOff.jv) (← loadU64 cData CfgOff.claim)

/-- v7 (council r12 veto A5, decision PROD-028): refuse a senior deposit whose minted shares are worth more than 1 bp less than the credit,
    `m * sv * 10000 >= credit * ss * 9999` (model `mintGuardOk`). With `m = floor(credit * ss / sv)` the residue
    `r = credit * ss - m * sv` is below `sv`, so the wrapping 64-bit subtraction is exact, and the guard is `r * 10000 <= credit * ss`
    (theorem `mint_guard_residue`); in the model that is `r / ss * 10000 + ceil((r % ss) * 10000 / ss) <= credit` (theorem `mint_guard_split_iff`, a
    `Nat` equivalence). The code evaluates the two steps of that split in `UInt64`, and `mulDiv64Ceil` takes the 128-bit slow path when `r % ss` is above
    2^32 - 1. That the `UInt64` code equals the model is TESTED, not proven (ci/check-btranche-guard-model.py, 100000 seeded random books plus boundary
    neighbours, and the rows btranche-findings9 D1.*; no Lean theorem is about the `UInt64` code). D1.boundary-over-refused is refused by the first `require` (mutant Bt13NoStage1 removes just that one and lands it: without it `credit - qa * 10000` wraps in `UInt64` when `qa > credit / 10000`), and
    D1.boundary-stage2-refused by the second alone (mutant Bt13NoStage2 lands it). A deposit that passes loses at most 1 bp of the credit plus one atom (`mint_guard_value_loss`) [CL-price-guard]. Not on the first-deposit path (`reseed`): there the price is 1 and the loss is the fixed dead shares. -/
@[noinline] def requirePriceGuard (credit ss sv m : UInt64) : SolanaM Unit := do
  let r := credit * ss - m * sv
  let qa := r / ss
  SolanaM.require (qa <= credit / 10000) BErr.priceGuard
  let t ← mulDiv64Ceil (r % ss) 10000 ss
  SolanaM.require (t <= credit - qa * 10000) BErr.priceGuard

/-- Op 1 (`DepositSenior`): a staker joins the senior class. The ledger is settled first, the money goes into the IM pool,
    shares are minted at the pre-deposit class price, and the cushion `jv * 10000 >= juniorMinBps * (sv + credit)` is enforced.
    Accounts (15): `0. cfg (W)`, `1. rec (W)` fresh-or-own 104 B receipt (fresh ones sign), `2. owner (S)`, `3. srcTok (W)`,
    `4. staging (W)`, `5. tranchePda`, `6. imRec (W)`, `7. pool (W)`, `8. dex (W)`, `9. mkt (W)`, `10. mint`, `11. dexVault (W)`,
    `12. tokProg`, `13. imProg`, `14. percProg`. v4: fixed accounts (the v3 sweep is gone; a newcomer is priced at the settled
    class value, like an IM deposit at `B`). v7: a deposit that is not a re-seed (`ss <= 1000 && sv == 0`: the first deposit, or one after the last real staker of a wiped-out class has left; senior value 0 with real stakers' shares left is refused 1075) is refused
    1090 when its shares are worth more than 1 bp less than the credit (`requirePriceGuard`; theorems `mint_guard_split_iff`, `mint_guard_loss_bound`). Ix data (25 B, v6: three words, shorter data is refused):
    `[1, amount, minShares, minJunior]`; `minJunior` is the least junior (`juniorKept`) the depositor accepts, refused
    1085 below it (council r5 VETO: v5 made it optional and the default client omitted it, so a junior release front-ran a deposit).
    The cushion and `minJunior` use the junior that stays after an announced release, `jv - min(jPending, jv)` (`juniorKept`). What a release
    can take, and why a release does not lower that amount: docs/btranche-design.md section 7.1 (JUNIOR-RELEASE). No deposit lands while an announced
    release is usable (1086, `requireNoLiveRelease`). -/
@[noinline] def handleDepositSenior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && ix.len >= 25) Err.invalidInstructionData   -- v6: `minJunior` is mandatory (council r5 VETO)
  let rec_       ← AccountView.nextCursor cfg
  let owner      ← AccountView.nextCursor rec_
  let srcTok     ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor srcTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner; requireNonDup srcTok; requireNonDup staging
  requireNonDup tranchePda; requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt
  requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 srcTok
  storeU64 accs 104 owner
  checkIm accs progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec_) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rec_) == RecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  let fresh := (← loadU32 rData RecOff.magic) == 0
  if fresh then
    SolanaM.require (← AccountView.isSigner rec_) Err.missingRequiredSignature
  else
    checkRecv rec_ cfg progId
    requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  requireFunded rec_; let amount    ← loadU64 ix.ptr 1
  let minShares ← loadU64 ix.ptr 9
  let credit ← depositIm accs amount
  let cData := AccountView.dataPtr cfg
  let sv ← loadU64 cData CfgOff.sv
  let ss ← loadU64 cData CfgOff.seniorShares
  let claim0 ← loadU64 cData CfgOff.claim
  if ss == 0 then
    SolanaM.require (sv == 0 && claim0 == 0) BErr.birthMismatch
  -- no real senior left (only the dead shares, which have no holder): a fully wiped class is re-seeded like the first
  -- deposit, and an open deficit of the dead shares is forgiven (otherwise no senior could ever join again)
  let reseed := ss <= DEAD_SHARES && sv == 0
  let claim := if reseed then 0 else if ss <= DEAD_SHARES && claim0 > sv then sv else claim0
  let minted ←
    if reseed then do
      SolanaM.require (credit > DEAD_SHARES) BErr.belowMin
      storeU64 cData CfgOff.seniorShares credit
      pure (credit - DEAD_SHARES)
    else do
      SolanaM.require (sv > 0) BErr.wipedOut
      -- council r1 #3: while the class has an open deficit the restoration belongs to the shares that took the loss;
      -- a newcomer would capture part of it, so deposits wait until it is restored (model `deposit_no_deficit`)
      SolanaM.require (claim <= sv) BErr.deficitOpen
      let m ← mulDiv64 credit ss sv
      SolanaM.require (m > 0) BErr.belowMin
      requirePriceGuard credit ss sv m
      storeU64 cData CfgOff.seniorShares (← checkedAdd64 ss m)
      pure m
  SolanaM.require (minted >= minShares) BErr.minSharesNotMet
  let sv' ← checkedAdd64 sv credit
  storeU64 cData CfgOff.sv sv'
  storeU64 cData CfgOff.claim (← checkedAdd64 claim credit)
  -- the cushion on the settled books: `jkeep * 10000 >= juniorMinBps * sv'`, where `jkeep` is the junior that stays after the
  -- announced release (v5 `JuniorNotice`); a depositor may also ask for at least `minJunior` of it (v5)
  let jkeep ← juniorKept cData
  requireRatio jkeep sv' (← loadU64 cData CfgOff.juniorMinBps)
  SolanaM.require (jkeep >= (← loadU64 ix.ptr 17)) BErr.juniorBelowMin
  requireNoLiveRelease cData
  if fresh then
    zeroWords rData 0 (RecOff.size >>> 3)
    storeU32 rData RecOff.magic MAGIC_BREC
    pubkeyCopy (rData + RecOff.cfg)   (AccountView.keyPtr cfg)
    pubkeyCopy (rData + RecOff.owner) (AccountView.keyPtr owner)
  storeU64 rData RecOff.shares (← checkedAdd64 (← loadU64 rData RecOff.shares) minted)
  log64 EVT_DEP_SENIOR credit minted sv' (← loadU64 cData CfgOff.seniorShares)

/-- v3 (council r2 #2, model `juniorDeposit`, theorem `junior_deposit_no_pump`): the credit first fills the open junior deficit,
    `jclaim' = max(jclaim, jv + credit)`, so a re-deposit after (self-dealt) bad debt buys no priority on later gains. -/
@[noinline] def finishJunior (cData : Ptr) (credit : UInt64) : SolanaM Unit := do
  let jv' ← checkedAdd64 (← loadU64 cData CfgOff.jv) credit
  storeU64 cData CfgOff.jv jv'
  let jc ← loadU64 cData CfgOff.jclaim
  storeU64 cData CfgOff.jclaim (if jc >= jv' then jc else jv')
  log64 EVT_DEP_JUNIOR credit jv' (← loadU64 cData CfgOff.sv) 0

/-- Op 2 (`DepositJunior`): the creator adds first-loss capital (`jv += credit`).
    Accounts (14): `0. cfg (W)`, `1. owner (S)` (== cfg.juniorOwner), `2. srcTok (W)`, `3. staging (W)`, `4. tranchePda`,
    `5. imRec (W)`, `6. pool (W)`, `7. dex (W)`, `8. mkt (W)`, `9. mint`, `10. dexVault (W)`, `11. tokProg`, `12. imProg`,
    `13. percProg`. Ix data (9 B): `[2, amount]`. -/
@[noinline] def handleDepositJunior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 14 && ix.len >= 9) Err.invalidInstructionData
  let owner      ← AccountView.nextCursor cfg
  let srcTok     ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor srcTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup owner; requireNonDup srcTok; requireNonDup staging; requireNonDup tranchePda
  requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 srcTok
  storeU64 accs 104 owner
  checkIm accs progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  let amount ← loadU64 ix.ptr 1
  let credit ← depositIm accs amount
  finishJunior cData credit

/-- Op 4 (`RequestExit`): open the exit ticket. Shares are NOT burned: they keep taking losses until completion. v2: the ledger is
    settled first and the ticket records the pending shares' claim share (`capVal`, `x*claim/ss`); the exit pays at most that share (gains while
    pending stay with the stayers) [CL-exit-capped], and the ticket can be completed within `exitWindow` slots after it unlocks [CL-ticket-window]. An
    expired ticket may be replaced by a new request (full delay again).
    v3: the ticket's cap is the shares' claim share (council r2 #6: a restoration of the leaver's own loss while pending reaches
    the leaver, gains above the claim stay with the stayers); CompleteExit pays `min(cap, live value)`.
    Accounts (6): `0. cfg (W)`, `1. rec (W)`, `2. owner (S)`, `3. imRec`, `4. pool`, `5. mkt`. Ix data (9 B): `[4, shares]`. -/
@[noinline] def handleRequestExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6 && ix.len >= 9) Err.invalidInstructionData
  let rec_  ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor rec_
  let imRec ← AccountView.nextCursor owner
  let pool  ← AccountView.nextCursor imRec
  let mkt   ← AccountView.nextCursor pool
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner; requireNonDup imRec; requireNonDup pool; requireNonDup mkt
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  pin imRec cData CfgOff.imReceipt BErr.pinMismatch
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  checkRecv rec_ cfg progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  let shares ← loadU64 ix.ptr 1
  SolanaM.require (shares > 0) BErr.badParams
  SolanaM.require (shares <= (← loadU64 rData RecOff.shares)) BErr.insufficient
  requireNoLiveTicket cData (← loadU64 rData RecOff.pending) (← loadU64 rData RecOff.unlock)
  let _ ← syncNow cData cfg pool imRec mkt
  let ss ← loadU64 cData CfgOff.seniorShares
  SolanaM.require (shares <= ss) BErr.birthMismatch
  -- v3 (council r2 #6, model `claimCap`): the cap is the claim share at request; the payout is `min(cap, live value at completion)`.
  let cap ← mulDiv64 shares (← loadU64 cData CfgOff.claim) ss
  let unlock ← checkedAdd64 (← getSlot) (← loadU64 cData CfgOff.exitDelay)
  storeU64 rData RecOff.pending shares
  storeU64 rData RecOff.unlock unlock
  storeU64 rData RecOff.capVal cap
  log64 EVT_REQ shares unlock cap 0

/-- Op 6 (`CancelExit`). Accounts (3): `0. cfg`, `1. rec (W)`, `2. owner (S)`. Ix data: `[6]`. -/
@[noinline] def handleCancelExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let rec_  ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor rec_
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner
  checkCfg cfg progId
  checkRecv rec_ cfg progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  SolanaM.require ((← loadU64 rData RecOff.pending) > 0) BErr.nothingPending
  log64 EVT_CANCEL (← loadU64 rData RecOff.pending) 0 0 0
  storeU64 rData RecOff.pending 0
  storeU64 rData RecOff.unlock 0
  storeU64 rData RecOff.capVal 0

/-- Op 5 (`CompleteExit`): after the ticket matured, burn the pending shares for their value at the settled class price.
    Accounts (15): `0. cfg (W)`, `1. rec (W)`, `2. owner (S)`, `3. destTok (W)`, `4. staging (W)`, `5. tranchePda`, `6. imRec (W)`,
    `7. pool (W)`, `8. dex (W)`, `9. mkt (W)`, `10. mint`, `11. dexVault (W)`, `12. tokProg`, `13. imProg`, `14. percProg`.
    Pays `min(cap, x * sv / SS)` on the settled books (Toly's IM exit rule one level up, IM:615-631, theorem `senior_exit_capped`).
    v4: fixed accounts, no sweep (council r3 #2). In the ledger model, an exit before a charge no bigger than the junior costs the stayers nothing (`exit_before_charge_within_junior`) [CL-within-junior]; the excess of a charge larger than the whole junior is shared by the stakers present when Core charges it (`exit_before_charge_bound`, the disclosed residual) [CL-exit-bound]. v5: no strict mode; CompleteExit reads `liveNav` and does not read `marketGate`. What can still refuse a completion: docs/btranche-design.md section 8.1 (EXIT-LIVENESS).
    Ix data: `[5]`. -/
@[noinline] def handleCompleteExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 15) Err.notEnoughAccountKeys
  let rec_       ← AccountView.nextCursor cfg
  let owner      ← AccountView.nextCursor rec_
  let destTok    ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor destTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner; requireNonDup destTok; requireNonDup staging
  requireNonDup tranchePda; requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt
  requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 destTok
  storeU64 accs 104 owner
  checkIm accs progId
  checkRecv rec_ cfg progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  let x ← loadU64 rData RecOff.pending
  SolanaM.require (x > 0) BErr.nothingPending
  let cData := AccountView.dataPtr cfg
  requireTicketLive cData (← loadU64 rData RecOff.unlock)
  SolanaM.require (x <= (← loadU64 rData RecOff.shares)) BErr.insufficient
  let _ ← syncNow cData cfg pool imRec mkt
  let sv ← loadU64 cData CfgOff.sv
  let claim ← loadU64 cData CfgOff.claim
  let ss ← loadU64 cData CfgOff.seniorShares
  SolanaM.require (x <= ss) BErr.birthMismatch
  -- pay min(live value, cap) (model `seniorExit`, theorem `senior_exit_capped`)
  let live ← mulDiv64 x sv ss
  let cap ← loadU64 rData RecOff.capVal
  let outVal := if live <= cap then live else cap
  let cOut ← mulDiv64 x claim ss
  let sv' := sv - outVal
  let claimCut := claim - cOut
  -- effects before the CPIs
  storeU64 cData CfgOff.seniorShares (ss - x)
  storeU64 cData CfgOff.sv sv'
  storeU64 cData CfgOff.claim (if claimCut >= sv' then claimCut else sv')
  storeU64 rData RecOff.shares ((← loadU64 rData RecOff.shares) - x)
  storeU64 rData RecOff.pending 0
  storeU64 rData RecOff.unlock 0
  storeU64 rData RecOff.capVal 0
  let paid ← exitIm accs outVal
  -- reconcile the books to the post-exit NAV (IM rounding dust is absorbed by the waterfall)
  let _ ← syncNow cData cfg pool imRec mkt
  log64 EVT_EXIT x outVal paid (← loadU64 cData CfgOff.sv)

/-- The junior gate (v4; v5 council r4 #2): `cfg` is a live tranche cfg of this program, `pool` and `mkt` are the cfg's own pinned
    pool and market, and either the market gate is not OPEN, or no real staker holds shares (`seniorShares <= DEAD_SHARES`: the
    junior covers no real staker); else 1088. It reads and does not write: it runs before the first write (`BufferTrancheVerify.junior_withdraw_gated`). Returns
    the gate. v6: the notice rule for the answers other than FINAL is JUNIOR-RELEASE (docs/btranche-design.md section 7.1; `requireNotice`). -/
-- repin: @[inline] (was @[noinline]; attribute change, body and `juniorGateChk_spec` unchanged): a fallible helper's UInt8 result
-- reaches its caller without an 8-bit mask fact, so the handler's gate compares were rejected by lean-svm's strict replay
@[inline] def juniorGateChk (cfg pool mkt : AccountView) (progId : Ptr) : SolanaM UInt8 := do
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  let gate ← marketGate pool mkt
  if gate == GATE_OPEN then
    SolanaM.require ((← loadU64 cData CfgOff.seniorShares) <= DEAD_SHARES) BErr.juniorLocked
  return gate

/-- Op 7 (`JuniorWithdraw`, v4, council lean-buffertranche-r3; v5 r4; v6 r5): the creator takes junior value out. Which market states and
    amounts it accepts (FINAL, notice, OPEN lock, cushion, no real staker), and what a depositor's `juniorKept` protects, are written
    in ONE place: docs/btranche-design.md section 7.1 (JUNIOR-RELEASE). Code order here: `juniorGateChk`, then `requireNotice` unless the gate
    is FINAL, then (FLAT with real stakers) `requireRatio`. Errors from this handler: 1084 `noticeRequired`, 1088 `juniorLocked`, 1069 `ratioBreached`; the payout is made by `exitIm`, so the exit-path refusals and issuer powers of docs/btranche-design.md section 8.1 (EXIT-LIVENESS) also apply.










    The gate is read before any write (`marketGate` is pure). The restore target is cut pro rata with the cut rounded UP (council r4
    LOW: the junior deficit does not grow relative to `jv`), kept at or above `jv'`.
    Accounts (14): `0. cfg (W)`, `1. owner (S)`, `2. destTok (W)`, `3. staging (W)`, `4. tranchePda`, `5. imRec (W)`, `6. pool (W)`,
    `7. dex (W)`, `8. mkt (W)`, `9. mint`, `10. dexVault (W)`, `11. tokProg`, `12. imProg`, `13. percProg`.
    Ix data (9 B): `[7, amount]`. -/
@[noinline] def handleJuniorWithdraw (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 14 && ix.len >= 9) Err.invalidInstructionData
  let owner      ← AccountView.nextCursor cfg
  let destTok    ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor destTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup owner; requireNonDup destTok; requireNonDup staging; requireNonDup tranchePda
  requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  -- the gate first, on the cfg's own pool and market, before any write (handler-level theorem `junior_withdraw_gated`)
  let gate ← juniorGateChk cfg pool mkt progId
  let cData := AccountView.dataPtr cfg
  let amount ← loadU64 ix.ptr 1
  -- v6 (council r5 VETO): the notice is required unless the market is FINAL; the release rule: docs/btranche-design.md section 7.1
  -- (JUNIOR-RELEASE)
  if gate != GATE_FINAL then requireNotice cData amount
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 destTok
  storeU64 accs 104 owner
  checkIm accs progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  SolanaM.require (amount > 0) BErr.badParams
  let _ ← syncNow cData cfg pool imRec mkt
  let real := (← loadU64 cData CfgOff.seniorShares) > DEAD_SHARES
  if gate == GATE_FINAL && !real then
    -- the dead shares have no holder and the market has final status, so no charge is possible: their value goes to the junior (sv + jv kept)
    let sv0 ← loadU64 cData CfgOff.sv
    storeU64 cData CfgOff.jv (← checkedAdd64 (← loadU64 cData CfgOff.jv) sv0)
    storeU64 cData CfgOff.jclaim (← checkedAdd64 (← loadU64 cData CfgOff.jclaim) sv0)
    storeU64 cData CfgOff.sv 0
    storeU64 cData CfgOff.claim 0
  let jv ← loadU64 cData CfgOff.jv
  SolanaM.require (amount <= jv) BErr.insufficient
  let jv' := jv - amount
  let jp ← loadU64 cData CfgOff.jPending
  if gate == GATE_FLAT && real then
    -- flat market with real stakers: the cut also keeps the cushion (the notice was checked above)
    requireRatio jv' (← loadU64 cData CfgOff.sv) (← loadU64 cData CfgOff.juniorMinBps)
  -- the announced amount is used up first
  if amount >= jp then
    storeU64 cData CfgOff.jPending 0
    storeU64 cData CfgOff.jUnlock 0
  else
    storeU64 cData CfgOff.jPending (jp - amount)
  -- junior restore target cut pro rata, the cut rounded UP (council r4 LOW), kept at or above jv'
  let jclaim ← loadU64 cData CfgOff.jclaim
  let jcOut ← mulDiv64Ceil amount jclaim jv
  let jcCut := if jcOut >= jclaim then 0 else jclaim - jcOut
  storeU64 cData CfgOff.jv jv'
  storeU64 cData CfgOff.jclaim (if jcCut >= jv' then jcCut else jv')
  let paid ← exitIm accs amount
  let _ ← syncNow cData cfg pool imRec mkt
  log64 EVT_JR_EXIT amount paid (← loadU64 cData CfgOff.jv) gate.toUInt64

/-- Op 8 (`JuniorNotice`, v5 council r4 #5; v6 council r5 #2): the creator announces a junior release of `amount` (0 withdraws the
    notice). It stores `jPending = amount` and `jUnlock = now + 2*exitDelay + 2*exitWindow` (model `noticeUnlock`); `requireNotice` (op 7)
    accepts it from `jUnlock` to `jUnlock + exitDelay + exitWindow`, then it expires (model `noticeUsable`). A new notice restarts the wait.
    What the delay gives a staker (`notice_reaction_window`, `notice_use_bounded`) and the deposit side (`juniorKept`, 1086): docs/btranche-design.md
    section 7.1 and 7.2 (JUNIOR-RELEASE).



    Accounts (2): `0. cfg (W)`, `1. owner (S)` (== cfg.juniorOwner). Ix data (9 B): `[8, amount]`. -/
@[noinline] def handleJuniorNotice (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 9) Err.invalidInstructionData
  let owner ← AccountView.nextCursor cfg
  requireNonDup cfg; requireNonDup owner
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  let amount ← loadU64 ix.ptr 1
  let now ← getSlot
  let d ← loadU64 cData CfgOff.exitDelay
  let w ← loadU64 cData CfgOff.exitWindow
  -- v6 (council r5 #2, model `noticeUnlock`): jUnlock = now + 2*exitDelay + 2*exitWindow (what that gives a staker: docs/btranche-design.md
  -- section 7.2)
  let unlock ← if amount == 0 then pure 0 else
    checkedAdd64 now (← checkedAdd64 (← checkedAdd64 d d) (← checkedAdd64 w w))
  storeU64 cData CfgOff.jPending amount
  storeU64 cData CfgOff.jUnlock unlock
  storeU64 cData CfgOff.jReqSlot now
  log64 EVT_JR_REQ amount unlock (← loadU64 cData CfgOff.jv) 0

/-- Op 10 (`CloseReceipt`): reclaim an empty receipt's rent. Accounts (2): `0. rec (W)`, `1. owner (W,S)`. Ix data: `[10]`. -/
@[noinline] def handleCloseReceipt (input : Ptr) : SolanaM Unit := do
  let (rec_, owner, _, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec_) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rec_) == RecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  SolanaM.require ((← loadU32 rData RecOff.magic) == MAGIC_BREC) PErr.invalidMagic
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  SolanaM.require ((← loadU64 rData RecOff.shares) == 0 && (← loadU64 rData RecOff.pending) == 0) BErr.insufficient
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_CLOSED
  let recLam ← AccountView.lamports rec_
  AccountView.setLamports owner (← checkedAdd64 (← AccountView.lamports owner) recLam)
  AccountView.setLamports rec_ 0

/-- Op 11 (`InitPins`, v2, council r1 #4): create the singleton `pins = PDA["btpn", bump]` that pins this cluster's Toly Core,
    Toly InsuranceModule and our Launcher. Only this program's upgrade authority may do it (read from its ProgramData), so
    nobody can front-run the pin after a deploy; one-shot (the PDA must still be an empty system account). Every InitTranche
    checks its `percProg` / `imProg` / `launcherProg` against these pins, so no tranche cfg owned by this program can sit over
    a fake Core, IM or launcher. (PositionCustody v2 `InitConfig` pattern.)
    Accounts (8): `0. pins (W)`, `1. authority (S, W)` payer, `2. selfProg` (this program's account), `3. programData`,
    `4. percProg`, `5. imProg`, `6. launcherProg`, `7. sysProg`. Ix data: `[11, bump]`. -/
@[noinline] def handleInitPins (input : Ptr) : SolanaM Unit := do
  let (n, pins, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 8 && ix.len >= 2) Err.invalidInstructionData
  let authority ← AccountView.nextCursor pins
  let selfProg  ← AccountView.nextCursor authority
  let progData  ← AccountView.nextCursor selfProg
  let percProg  ← AccountView.nextCursor progData
  let imProg    ← AccountView.nextCursor percProg
  let lProg     ← AccountView.nextCursor imProg
  let sysProg   ← AccountView.nextCursor lProg
  requireNonDup pins; requireNonDup authority; requireNonDup selfProg; requireNonDup progData
  requireNonDup percProg; requireNonDup imProg; requireNonDup lProg; requireNonDup sysProg
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable authority) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable pins) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isSigner pins)) BErr.badPins
  -- the upgrade authority: selfProg = this program (`Program { programdata }`), progData = `ProgramData { slot, Some(auth) }`
  requireKeyEq (AccountView.keyPtr selfProg) progId BErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr selfProg)) BErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen selfProg) >= 36) BErr.notUpgradeAuth
  let spData := AccountView.dataPtr selfProg
  SolanaM.require ((← loadU32 spData 0) == 2) BErr.notUpgradeAuth
  SolanaM.require (← key4Eq (spData + 4) (AccountView.keyPtr progData)) BErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr progData)) BErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen progData) >= 45) BErr.notUpgradeAuth
  let pdData := AccountView.dataPtr progData
  SolanaM.require ((← loadU32 pdData 0) == 3 && (← loadU8 pdData 12) == 1) BErr.notUpgradeAuth
  SolanaM.require (← keyAtEq (pdData + 13) (AccountView.keyPtr authority)) BErr.notUpgradeAuth
  -- the pins: three distinct executable programs, none of them this one
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) BErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr imProg) progId)) BErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr lProg) progId)) BErr.progMismatch
  SolanaM.require (← AccountView.isExecutable percProg) BErr.progMismatch
  SolanaM.require (← AccountView.isExecutable imProg) BErr.progMismatch
  SolanaM.require (← AccountView.isExecutable lProg) BErr.progMismatch
  -- one-shot creation (IM:453-461 pattern): the runtime derives the PDA from the seeds, so a pins key that is not
  -- PDA["btpn", bump] fails the signed CPIs
  SolanaM.require ((← AccountView.dataLen pins) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  let bump ← loadU8 ix.ptr 1
  -- v3 (council r2 #5): only the canonical bump, so the pins are a true singleton
  -- repin: was `SolanaM.require (bump == (← requireCanonicalPins pins progId)) BErr.badPins`; same test on the bytes widened to UInt64
  SolanaM.require (bump.toUInt64 == (← requireCanonicalPins pins progId)) BErr.badPins
  let curLam ← AccountView.lamports pins
  if curLam < PINS_RENT then
    systemTransfer sysProg authority pins (PINS_RENT - curLam)
  cpiAllocPins sysProg pins bump
  cpiAssignPins sysProg pins progId bump
  let d := AccountView.dataPtr pins
  zeroWords d 0 (PinsOff.size >>> 3)
  storeU32 d PinsOff.magic MAGIC_BPIN
  storeU8  d PinsOff.bump bump
  pubkeyCopy (d + PinsOff.percProg)     (AccountView.keyPtr percProg)
  pubkeyCopy (d + PinsOff.imProg)       (AccountView.keyPtr imProg)
  pubkeyCopy (d + PinsOff.launcherProg) (AccountView.keyPtr lProg)
  log64 EVT_CANCEL 0 2 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInit input
  else if op == 1 then handleDepositSenior input
  else if op == 2 then handleDepositJunior input
  else if op == 3 then handleSync input
  else if op == 4 then handleRequestExit input
  else if op == 5 then handleCompleteExit input
  else if op == 6 then handleCancelExit input
  else if op == 7 then handleJuniorWithdraw input
  else if op == 8 then handleJuniorNotice input
  else if op == 10 then handleCloseReceipt input
  else if op == 11 then handleInitPins input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.BufferTranche
