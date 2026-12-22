/-
  Percolator.NftMath
  **Module M5 (V2.2 port): position NFT + Token-2022 transfer hook — pure kernel.**

  Ported from V2.2 `percolator-nft` @ `99373bd` (branch `chore/v22-nft-lock-t22`, the source that
  reproduces the deployed bytes): `processor.rs` (MintPositionNft / Burn / EmergencyBurn /
  ReconcileBurnedNft), `transfer_hook.rs` (`process_execute`), `cpi_v16.rs` (`verify_bound_leg`,
  `emergency_burn_ok`, `transfer_gate_check`), `state_v16.rs`, `token2022.rs`; and the wrapper side
  of `percolator-prog` V2.2 (`nft_holder_auth_decision`, `authorize_owner_or_nft_holder`,
  `b3_check_and_rewrite_owner`, `unwrap_check_and_rewrite_owner`, `is_pinned_nft_program`,
  `handle_withdraw` E2 path).
  Statements: `~/v22-lean-1203/port-notes/STATEMENTS-M5-nft.md` (Parts A–G, + "Review fixes (4 Dec)").

  SPEC DEPARTURE
  * What departs. Toly's core has no transferable position token and no external program in any
    exit path: `Portfolio.owner` is written only by `InitPortfolio` and every exit is a core op
    signed by that owner (Thm 4a `op7_withdraw_succeeds_on_flat`). V2.2 adds (1) a Token-2022 NFT
    whose holder controls an escrowed portfolio, (2) a transfer-hook program that gates NFT
    transfers, (3) an escrow owner (the NFT program's `mint_authority` PDA) so that the NFT program
    sits between the holder and the core.
  * Port design forced by the Lean core (no owner-rewrite op): the satellite creates the portfolio
    already owned by the escrow PDA `E` and RELAYS owner-gated core ops (Op 7 withdraw, bound-market
    trades; `claim` is an optional convenience relay) after checking the control proof. Core Op 17
    (`handleClaimResolved`) is PERMISSIONLESS in the Lean core (no signer, no owner check) and pays
    into the portfolio itself, so it is modelled as the direct op `coreClaim` (anyone, any time),
    followed by the core `sweepResolvedDust` (`sweep`, the only op that writes `I`; Gemini P0-2).
    The satellite is in the exit path; the Token-2022 hook is NOT (it is only in the transfer
    path). Consequences, stated as departures:
    (a) exit liveness depends on the satellite's code AND its BPF upgrade authority (M10);
    (b) `E` is ONE shared owner for every NFT portfolio, so Thm 4a's censorship half
        (`can_always_withdraw_after_nonsigning_trace`, trace not signed by the owner) does not
        transfer as stated — it needs a per-portfolio replacement (satellite obligation S3);
    (c) because `E` signs for everyone, the satellite must bind the portfolio account it passes to
        the core to the record's portfolio (confused deputy, satellite obligation S4).
  * V2.2 hands a live position back unwrapped (tag 82) on Burn and on ReconcileBurnedNft. The port
    cannot rewrite the owner, so it REBINDS instead: permissionless `reconcile` (after a direct
    Token-2022 burn) marks the record `recovered` and binds control to `lastHolder` (no payout;
    capital, open legs and any pending receipt stay in place and remain operable by that key);
    satellite `burn` needs capital = 0, no pending receipt AND a flat portfolio (compiled
    CloseAccount needs capital = locked MM = legs = MM = IM = 0, Program.lean:2228; Gemini P0-1)
    and CLOSES the portfolio (the core CloseAccount as `E`), so no later deposit can land in an
    orphan.
  * Spec-compliant alternative (documented, not adopted): an NFT that only MIRRORS ownership
    (no escrow, no relay); withdraw is the plain core Op 7 by the owner and never touches the NFT
    program or its hook.
  * The verbatim transfer gate placed in the exit path (including claim) is a permanent brick
    (`hookInPath_bricks_forever`; one-line reason `claim_never_hookInPath`: claim needs the
    resolved receipt that the gate refuses). This is ONE variant, not a proof that every
    hook-in-exit design is unsafe; the general reason to keep the hook out of the exit path is
    that it is an external, upgradable program (M10). The V2.2 / port design (`Mode.hookFree`) is
    proved live (`exit_liveness_hookFree`, `no_stranding`, `no_unreachable`).
  * Port hardening vs V2.2 (strengthenings, logged): the hook refuses a destination token account
    owned by `E` (M13; V2.2 refuses only the zero pubkey) and a destination WITHOUT ImmutableOwner
    (M12; otherwise Token-2022 `SetAuthority(AccountOwner)` moves control with no hook, bypassing
    both the transfer gate and the `lastHolder` record). Modelled by `Tok.immut`, `Op.setOwner`
    and the hook guard; proved by `setOwner_keeps_holder` / `holder_immutable`.
  * Hook/metadata authorities: V2.2 `99373bd` sets the TransferHook and MetadataPointer authorities
    to NONE (#184 (3.1)); `pinned` follows it (Gemini P1-4; the pre-review `hookAuth = E` was a
    misstatement of the source of record).
  * Open positions (Gemini P1-2): the kernel has no trade / close-leg relay; `Live` is vacuous on an
    open, non-resolved position and claims nothing there. Proved instead: unique control, control
    survives every core event, `live_after_flatten`. Unwind liveness = satellite obligation S6.
  * Solana account reaping (Gemini P1-5): the Lean `SolanaM` keeps a closed account (MAGIC_CLOSED),
    so E2 / `closed_frozen` are true of the Lean core; on Solana a 0-lamport account is reaped at
    tx end and its address can be re-created by its creator (keypair signature or owning program)
    — then `InitPortfolio` with owner `E` needs the satellite. Satellite obligation S5: the record
    binds `(portfolioKey, portfolioId)` (V2.2 S1-2 incarnation id; `DexOff.nextPortfolioId` is
    monotone), so a re-created portfolio is a NEW incarnation no old record controls.
  * Model over-approximations (stronger adversary): `transfer` takes no signer (Token-2022 enforces
    owner/delegate authority; trust base, like M10); `coreEvent` sets flags / flatness / a receipt
    arbitrarily; the relay's Op 7 guard `op7Guard` keeps only the NECESSARY conditions of Op 7
    (amount > 0, ≤ capital, buckets) and ignores the margin check, so every compiled Op 7 success
    is a model success. Liveness is stated under `coreOk` = `op7Guard` ∧ flat (= Thm 4a's
    hypotheses), which the satellite must refine (S1).

  TIES TO THE CORE. Abstract FOUR-bucket record `Buckets` (upstream 74d0e1ba removed the S bucket);
  `bucketsOf_inv` is a BRIDGE from the upstream core invariant `Spec.ChainDexConserved df c` on the
  persistent account database `Chain` (buckets read from the real dex / SPL vault bytes,
  `Percolator.ChainBuckets`) to `Inv` (not yet a refinement of relay steps — that is S2);
  `bucketsOf_inv_trace` is the `Promises.PercolatorAgaveTrace` form from a `ChainGlobalInv` start.
  Option B (comparison only): `Buckets5` / `Inv5` / `bucketsOf5_inv` with `S` read as 0.
  Conservation is Toly's form `C + I + R + F = V ∧ V ≤ T_actual` (`step_conservation`,
  `run_conservation`); insurance: no satellite op writes `I` (`sat_ops_keep_I`), `I` moves only by
  the core dust sweep (`sweep_insurance`, whose non-insurance sink is now `F`); the satellite's real
  obligation (S2) is "never CPI Op 9; every core CPI is a verified `Program.dispatch` step",
  inheriting upstream 74d0e1ba's `Promises.PercolatorAgaveTrace.preserves_globalInv` (4-bucket
  conservation + receipt-share bound). Per-market isolation / footprint: `footprint` (G1) +
  `coreClaim_moves_own_receipt` / `claim_moves_own_receipt`. can_always_withdraw (Thm 4a/4b, compiled
  Op 7 withdraw; on 74d0e1ba the per-portfolio trace facts are `Promises.pfl_ownerGated_over_trace`
  and the bounded ledger fold `Promises.fold_boundedLedgerChain_of_active`, not re-checked against
  this abstract layer here): abstract layer `exit_liveness_hookFree` / `no_stranding`
  / `no_unreachable`, refined by S1–S8 (STATEMENTS-M5-nft.md).
  1ec11db NOTE: the core receipt account and the receipt-share clause of `ChainGlobalInv` are gone
  (insurance LP shares moved to the external `InsuranceModule`; `ChainGlobalInv` is now
  `ChainDexConserved` ∧ per-market S1(a) / ADL pro-rata / `ChainMktMaxFrontValid`). Mentions of the
  "receipt-share bound" below refer to 74d0e1ba; the theorems used only the dex conjunct and are
  unchanged. Op 9 WithdrawInsurance is now gated by the birth-frozen `Market.insuranceAuth`, so S2
  is additionally enforced by the core whenever the satellite is not `insuranceAuth`. Since 4fcb8ac
  `I_m` also moves by bounded fronting / senior repayment (core steps, not satellite ops), so
  `sat_ops_keep_I` is unaffected but the abstract "I moves only by the dust sweep" reading is an
  under-approximation of the core (fronting-aware satellite pass = follow-up).

  V2.2 FINDING (Gemini P0-3, our code, logged for Khubair, Rust not edited): Part A′ proves that
  V2.2's unsigned escrowed terminal-payout guard admits the escrow PDA itself as payee
  (`v22_unsigned_escrow_self_payee`, `v22_unsigned_escrow_bypass`) and that the holder-only fix is
  sound and keeps intended liveness (`terminalPayoutFixed_sound`, `terminalPayoutFixed_keeps`).

  STRICTLY PURE KERNEL: `[propext, Classical.choice, Quot.sound]` only. No sorry, no axiom,
  no native_decide, no bv_decide, no maxHeartbeats.
-/
import Percolator.ChainBuckets

namespace Percolator.NftMath

/-- Public keys, abstracted. `0` is the zero pubkey. -/
abbrev Key := Nat

/-! ===========================================================================
    PART A — holder-authorization decision (port of `nft_holder_auth_decision`)
    =========================================================================== -/

/-- The 16 inputs of the wrapper's pure verdict `nft_holder_auth_decision`. -/
structure AuthIn where
  portfolioOwner       : Key
  expectedMintAuth     : Key
  pdaOwnerIsNftProgram : Bool
  pdaPortfolioAccount  : Key
  portfolioKey         : Key
  pdaIsCanonical       : Bool
  pdaMarketGroup       : Key
  portfolioMarketGroup : Key
  pdaPortfolioId       : Nat
  portfolioId          : Nat
  boundMint            : Key
  ataMint              : Key
  signer               : Key
  ataOwner             : Key
  ataAmount            : Nat
  ataInitialized       : Bool
deriving DecidableEq, Repr

/-- Verbatim port of `nft_holder_auth_decision` (v16_program.rs:44853). -/
def holderAuth (a : AuthIn) : Bool :=
  a.portfolioOwner == a.expectedMintAuth && a.pdaOwnerIsNftProgram &&
  a.pdaPortfolioAccount == a.portfolioKey && a.pdaIsCanonical &&
  a.pdaMarketGroup == a.portfolioMarketGroup && a.portfolioId != 0 &&
  a.pdaPortfolioId == a.portfolioId && a.ataMint == a.boundMint &&
  a.ataOwner == a.signer && a.ataAmount == 1 && a.ataInitialized

/-- `authorize_owner_or_nft_holder_raw`: owner path OR holder path. -/
def authorize (a : AuthIn) : Bool := a.portfolioOwner == a.signer || holderAuth a

/-- **A1** Every conjunct is load-bearing: the verdict is exactly their conjunction. -/
theorem holderAuth_iff (a : AuthIn) :
    holderAuth a = true ↔
      (a.portfolioOwner = a.expectedMintAuth ∧ a.pdaOwnerIsNftProgram = true ∧
       a.pdaPortfolioAccount = a.portfolioKey ∧ a.pdaIsCanonical = true ∧
       a.pdaMarketGroup = a.portfolioMarketGroup ∧ a.portfolioId ≠ 0 ∧
       a.pdaPortfolioId = a.portfolioId ∧ a.ataMint = a.boundMint ∧
       a.ataOwner = a.signer ∧ a.ataAmount = 1 ∧ a.ataInitialized = true) := by
  unfold holderAuth
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩

/-- **A2** On an escrowed portfolio (owner = the NFT program's PDA) a real signer (≠ the PDA)
    is authorized ONLY through the holder path. -/
theorem escrowed_signer_must_be_holder (a : AuthIn)
    (hEsc : a.portfolioOwner = a.expectedMintAuth) (hSig : a.signer ≠ a.expectedMintAuth)
    (hAuth : authorize a = true) : holderAuth a = true := by
  unfold authorize at hAuth
  simp only [Bool.or_eq_true, beq_iff_eq] at hAuth
  rcases hAuth with h | h
  · exact absurd (h.symm.trans hEsc) hSig
  · exact h

/-- A concrete accepting input (genuine holder of an escrowed portfolio). -/
def authWitness : AuthIn :=
  { portfolioOwner := 1, expectedMintAuth := 1, pdaOwnerIsNftProgram := true,
    pdaPortfolioAccount := 30, portfolioKey := 30, pdaIsCanonical := true,
    pdaMarketGroup := 40, portfolioMarketGroup := 40, pdaPortfolioId := 7, portfolioId := 7,
    boundMint := 20, ataMint := 20, signer := 5, ataOwner := 5, ataAmount := 1,
    ataInitialized := true }

/-- **A3** The accept path is reachable (anti-vacuity, mirrors the Kani reachability harness). -/
theorem holderAuth_accept_reachable : ∃ a, holderAuth a = true := ⟨authWitness, by decide⟩

example : authorize authWitness = true ∧ authWitness.signer ≠ authWitness.expectedMintAuth := by
  decide
/-- A2 is not vacuous: its three hypotheses hold together. -/
example : authWitness.portfolioOwner = authWitness.expectedMintAuth ∧
    authWitness.signer ≠ authWitness.expectedMintAuth ∧ authorize authWitness = true := by decide
/-- Load-bearing sample: flipping only `ataAmount` to 2 rejects. -/
example : holderAuth { authWitness with ataAmount := 2 } = false := by decide

/-! ---------------------------------------------------------------------------
    PART A′ — V2.2 escrowed terminal-payout guard (Gemini P0-3; V2.2 Rust, OUR code; logged in
    seats/m5-gfix/FINDINGS.md for Khubair; Rust NOT edited)

    `authorize` is sound only when its `signer` field is a REAL transaction signer: A2 needs
    `signer ≠ expectedMintAuth`, which a tx signature guarantees (a PDA cannot sign a tx) but an
    arbitrary account key does not. V2.2 `require_signer_for_escrowed_terminal_payout`
    (v16_program.rs:50849-50914) calls `authorize_owner_or_nft_holder_raw` on the UNSIGNED path
    with `signer := owner.key` (:50899), and that function's first line (:44739) is the
    `portfolio_owner == signer` short-circuit, so passing the escrow PDA itself (unsigned) as
    `accounts[0]` passes the guard without any holder proof, and the payout goes to an
    escrow-PDA-owned token account no instruction can move (dest bound to `owner.key`, :30482).
    --------------------------------------------------------------------------- -/

/-- V2.2 guard (`signed` = `owner.is_signer`): signed passes; an unsigned call on an escrowed
    portfolio needs `authorize` with the unsigned key in the `signer` slot. (Registry-absent and
    trio-absent branches abstracted: the trio fields are inputs of `holderAuth`.) -/
def terminalPayoutV22 (signed : Bool) (a : AuthIn) : Bool :=
  signed || a.portfolioOwner != a.expectedMintAuth || authorize a

/-- The fix (holder-only verifier on the unsigned path; no owner short-circuit). -/
def terminalPayoutFixed (signed : Bool) (a : AuthIn) : Bool :=
  signed || a.portfolioOwner != a.expectedMintAuth || holderAuth a

/-- **A4 (V2.2 bug, universal form)** On an escrowed portfolio, an UNSIGNED call whose
    `accounts[0]` is the escrow PDA itself passes the V2.2 guard for EVERY value of the holder
    proof inputs (registry / NFT PDA / token account are never read). -/
theorem v22_unsigned_escrow_self_payee (a : AuthIn)
    (hEsc : a.portfolioOwner = a.expectedMintAuth) (hKey : a.signer = a.expectedMintAuth) :
    terminalPayoutV22 false a = true := by
  simp [terminalPayoutV22, authorize, hEsc, hKey]

/-- Unsigned call, escrowed portfolio, `accounts[0]` = the escrow PDA (key 1), and every
    holder-proof field invalid (NFT PDA not owned by the NFT program, empty uninitialized token
    account owned by nobody). -/
def bypassIn : AuthIn :=
  { authWitness with signer := 1, ataOwner := 0, ataAmount := 0, pdaOwnerIsNftProgram := false, ataInitialized := false }

/-- **A4 (counterexample)** Concretely: unsigned, escrowed, `accounts[0]` = escrow PDA, every
    holder-proof field invalid — V2.2 admits it, the holder verdict refuses, the fix refuses. -/
theorem v22_unsigned_escrow_bypass :
    ∃ a, a.portfolioOwner = a.expectedMintAuth ∧ a.signer = a.expectedMintAuth ∧
      holderAuth a = false ∧ terminalPayoutV22 false a = true ∧
      terminalPayoutFixed false a = false :=
  ⟨bypassIn, by decide⟩

/-- **A5 (fix sound)** With the holder-only verifier, an unsigned payout of an escrowed portfolio
    is admitted ONLY with a valid holder proof (whatever key is in `accounts[0]`). -/
theorem terminalPayoutFixed_sound (a : AuthIn) (hEsc : a.portfolioOwner = a.expectedMintAuth)
    (h : terminalPayoutFixed false a = true) : holderAuth a = true := by
  simpa [terminalPayoutFixed, hEsc] using h

/-- **A5' (fix keeps the intended liveness)** The fix admits every call V2.2 admits through the
    holder path or a signature, and every non-escrowed call: it only removes the PDA self-payee. -/
theorem terminalPayoutFixed_keeps (signed : Bool) (a : AuthIn)
    (h : terminalPayoutV22 signed a = true) (hne : signed = true ∨ a.portfolioOwner ≠ a.signer ∨
      a.portfolioOwner ≠ a.expectedMintAuth ∨ holderAuth a = true) :
    terminalPayoutFixed signed a = true := by
  unfold terminalPayoutV22 authorize at h
  unfold terminalPayoutFixed
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h ⊢
  rcases hne with h1 | h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases h with (h2 | h2) | h2 | h2
    · exact Or.inl (Or.inl h2)
    · exact Or.inl (Or.inr h2)
    · exact absurd h2 h1
    · exact Or.inr h2
  · exact Or.inl (Or.inr h1)
  · exact Or.inr h1

/-- A5 / A5' non-vacuity: the genuine holder (unsigned, escrowed) is paid under the fix. -/
example : terminalPayoutFixed false authWitness = true ∧
    authWitness.portfolioOwner = authWitness.expectedMintAuth := by decide
example : terminalPayoutV22 false authWitness = true ∧
    (authWitness.portfolioOwner ≠ authWitness.signer) := by decide

/-! ===========================================================================
    PART B (ledger) — Token-2022 token accounts of one mint
    =========================================================================== -/

/-- Point update of a function. -/
def upd {β : Type} (f : Key → β) (k : Key) (v : β) : Key → β := fun x => if x = k then v else f x

@[simp] theorem upd_same {β : Type} (f : Key → β) (k : Key) (v : β) : upd f k v k = v := by
  simp [upd]

theorem upd_ne {β : Type} (f : Key → β) {k x : Key} (v : β) (h : x ≠ k) : upd f k v x = f x := by
  simp [upd, h]

/-- The token accounts of one mint: addresses, owner wallet, initialized flag, balance, and
    whether the account's owner is immutable (Token-2022 ImmutableOwner; canonical ATAs). -/
structure Tok where
  accts : List Key
  owner : Key → Key
  init  : Key → Bool
  bal   : Key → Nat
  immut : Key → Bool

/-- Total supply of the mint = sum of balances over its token accounts. -/
def supply (t : Tok) : Nat := (t.accts.map t.bal).sum

/-- No token accounts (a closed or never-created mint). -/
def Tok.empty : Tok := ⟨[], fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩

theorem sum_map_upd_notin (l : List Key) (f : Key → Nat) {k : Key} (v : Nat) (hk : k ∉ l) :
    (l.map (upd f k v)).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hk
    simp only [List.map_cons, List.sum_cons, ih hk.2, upd_ne f v (Ne.symm hk.1)]

theorem sum_map_upd_mem (l : List Key) (f : Key → Nat) {k : Key} (v : Nat)
    (hnd : l.Nodup) (hk : k ∈ l) :
    (l.map (upd f k v)).sum + f k = (l.map f).sum + v := by
  induction l with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : k = x
    · subst hx
      rw [sum_map_upd_notin xs f v hnd.1, upd_same]; omega
    · have hk' : k ∈ xs := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h hx
        · exact h
      have := ih hnd.2 hk'
      rw [upd_ne f v (Ne.symm hx)]; omega

theorem le_sum_of_mem (l : List Key) (f : Key → Nat) {a : Key} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst h; omega
    · have := ih h; omega

theorem two_le_sum (l : List Key) (f : Key → Nat) {a1 a2 : Key} (hnd : l.Nodup)
    (h1 : a1 ∈ l) (h2 : a2 ∈ l) (hne : a1 ≠ a2) : f a1 + f a2 ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h1 with e1 | e1 <;> rcases List.mem_cons.mp h2 with e2 | e2
    · exact absurd (e1.trans e2.symm) hne
    · subst e1; have := le_sum_of_mem xs f e2; omega
    · subst e2; have := le_sum_of_mem xs f e1; omega
    · have := ih hnd.2 e1 e2; omega

/-- **B1** With supply ≤ 1, at most one token account holds the NFT. -/
theorem holder_unique (t : Tok) (hnd : t.accts.Nodup) (hs : supply t ≤ 1) {a1 a2 : Key}
    (h1 : a1 ∈ t.accts) (hb1 : t.bal a1 = 1) (h2 : a2 ∈ t.accts) (hb2 : t.bal a2 = 1) :
    a1 = a2 := by
  by_cases hne : a1 = a2
  · exact hne
  · have := two_le_sum t.accts t.bal hnd h1 h2 hne
    unfold supply at hs; omega

example : ∃ t : Tok, t.accts.Nodup ∧ supply t ≤ 1 ∧ 10 ∈ t.accts ∧ t.bal 10 = 1 :=
  ⟨⟨[10, 11], fun _ => 5, fun _ => true, fun x => if x = 10 then 1 else 0, fun _ => true⟩,
    by decide⟩

/-! ===========================================================================
    PART B (world) — escrowed portfolios, NFT records, mint configs, core buckets
    =========================================================================== -/

/-- Abstract transfer-gate flags (V2.2 `leg_transfer_gate` / B-3 guardrail 3:
    liquidation lock, stale, close in progress, resolved payout receipt present).
    (V2.2's gate also refuses when there is NO active bound leg; the port position is born
    empty, so that conjunct is dropped — departure M4b.) -/
structure Flags where
  liqLock  : Bool
  stale    : Bool
  closing  : Bool
  resolved : Bool
deriving DecidableEq, Repr

/-- The hook's transfer gate: transferable iff no flag is set. -/
def gate (f : Flags) : Bool := !f.liqLock && !f.stale && !f.closing && !f.resolved

def Flags.clean : Flags := ⟨false, false, false, false⟩

/-- A core portfolio, abstracted to owner, free capital, gate flags, the per-portfolio resolved
    payout receipt (meaningful while `flags.resolved`), flatness (no legs, no locked margin:
    Thm 4a's precondition) and the core `MAGIC_CLOSED` stamp. -/
structure Pfl where
  owner   : Key
  capital : Nat
  flags   : Flags
  receipt : Nat
  flat    : Bool
  closed  : Bool
deriving DecidableEq, Repr

/-- The portfolio the satellite creates at MintPositionNft: owned by `E`, empty, flat, open. -/
def Pfl.fresh (E : Key) : Pfl := ⟨E, 0, Flags.clean, 0, true, false⟩

/-- The satellite's PositionNft record for one portfolio. `recovered = true` after the
    permissionless reconcile of a directly-burned NFT: control is then bound to `lastHolder`
    (the port's analogue of V2.2's unwrap-to-`last_holder`). -/
structure Rec where
  mint       : Key
  lastHolder : Key
  recovered  : Bool
deriving DecidableEq, Repr

/-- Token-2022 mint authorities relevant here (TransferHook program + authority, MetadataPointer
    authority, close authority, freeze authority, mint authority). `none` = Token-2022
    `OptionalNonZeroPubkey` zero = no authority (immutable). -/
structure Cfg where
  hookProg   : Key
  hookAuth   : Option Key
  metaAuth   : Option Key
  closeAuth  : Key
  freezeAuth : Key
  mintAuth   : Option Key
deriving DecidableEq, Repr

/-- Core four buckets (upstream 74d0e1ba 128-byte dex: no `S` / `totalSurplus`) plus `T` = actual
    SPL vault balance. -/
structure Buckets where
  C : Nat
  I : Nat
  R : Nat
  F : Nat
  V : Nat
  T : Nat
deriving DecidableEq, Repr

/-- Toly's 4-bucket conservation form: `C + I + R + F = V ∧ V ≤ T_actual`. -/
def Inv (b : Buckets) : Prop := b.C + b.I + b.R + b.F = b.V ∧ b.V ≤ b.T

/-- Deployment constants: the escrow PDA `E` (`["mint_authority"]` of the satellite) and the
    satellite / hook program id `SAT`. -/
structure Ctx where
  E   : Key
  SAT : Key

/-- Mint config written at MintPositionNft (V2.2 `99373bd` processor.rs:539-575, #184 (3.1),
    Gemini P1-4): hook program = satellite; TransferHook authority and MetadataPointer authority
    = NONE (zero pubkey: hook program id permanently immutable, even across an upgrade); close
    and freeze authority (#121, inert) = the PDA; mint authority burned
    (`set_mint_authority_none`). -/
def pinned (c : Ctx) : Cfg := ⟨c.SAT, none, none, c.E, c.E, none⟩

structure W where
  pfl : Key → Option Pfl
  recs : Key → Option Rec
  tok : Key → Tok
  cfg : Key → Option Cfg
  b   : Buckets

/-- Where the hook verdict sits: only in the transfer path (V2.2 / port) or ALSO in every exit. -/
inductive Mode where
  | hookFree
  | hookInPath
deriving DecidableEq, Repr

def modeOk (md : Mode) (f : Flags) : Prop := md = .hookFree ∨ gate f = true

instance (md : Mode) (f : Flags) : Decidable (modeOk md f) := by unfold modeOk; infer_instance

/-- `a` is an initialized token account of mint `m`, owned by `s`, holding the NFT. -/
def holds (w : W) (m a s : Key) : Prop :=
  a ∈ (w.tok m).accts ∧ (w.tok m).owner a = s ∧ (w.tok m).init a = true ∧ (w.tok m).bal a = 1

instance (w : W) (m a s : Key) : Decidable (holds w m a s) := by unfold holds; infer_instance

/-- The satellite's control proof for record `r`: the holder of the live NFT (account `a`), or,
    once recovered, the bound `lastHolder` (no NFT needed). -/
def auth (w : W) (r : Rec) (a s : Key) : Prop :=
  (r.recovered = true ∧ s = r.lastHolder) ∨ (r.recovered = false ∧ holds w r.mint a s)

instance (w : W) (r : Rec) (a s : Key) : Decidable (auth w r a s) := by
  unfold auth; infer_instance

/-- The NECESSARY conditions of compiled Op 7 for amount `amt` (Program.lean:1122-1163:
    `amount > 0`, free capital, vault buckets). The margin check is NOT modelled, so the relay
    step over-approximates Op 7 enabledness (sound for safety). -/
def op7Guard (b : Buckets) (pf : Pfl) (amt : Nat) : Prop :=
  0 < amt ∧ amt ≤ pf.capital ∧ amt ≤ b.C ∧ amt ≤ b.V ∧ amt ≤ b.T

instance (b : Buckets) (pf : Pfl) (amt : Nat) : Decidable (op7Guard b pf amt) := by
  unfold op7Guard; infer_instance

/-- Liveness hypothesis = Thm 4a's hypotheses (`op7_withdraw_succeeds_on_flat`): Op 7's guard on
    a FLAT portfolio. Under it the compiled Op 7 succeeds (refinement = satellite obligation S1). -/
def coreOk (b : Buckets) (pf : Pfl) (amt : Nat) : Prop := op7Guard b pf amt ∧ pf.flat = true

instance (b : Buckets) (pf : Pfl) (amt : Nat) : Decidable (coreOk b pf amt) := by
  unfold coreOk; infer_instance

/-- A fresh 1-of-1 mint: one canonical ATA `a` (ImmutableOwner) owned by `s` holding the unit. -/
def mintTok (s a : Key) : Tok :=
  ⟨[a], fun _ => s, fun _ => true, fun x => if x = a then 1 else 0, fun _ => true⟩

/-- `s` can act on portfolio `p` through the satellite (the owner path needs signer = `E`,
    impossible). -/
def canAct (c : Ctx) (w : W) (p s : Key) : Prop :=
  s ≠ c.E ∧ ∃ r pf a, w.recs p = some r ∧ w.pfl p = some pf ∧ pf.owner = c.E ∧ auth w r a s

/-- Add a fresh (balance 0, initialized) token account `a` owned by `o`; `im` = ImmutableOwner. -/
def openTok (t : Tok) (a o : Key) (im : Bool) : Tok :=
  ⟨a :: t.accts, upd t.owner a o, upd t.init a true, upd t.bal a 0, upd t.immut a im⟩

/-- The world after reconciling record `r` of portfolio `p`: control rebound to `lastHolder`,
    the burned mint closed. Portfolio and buckets untouched. -/
def reconciled (w : W) (p : Key) (r : Rec) : W :=
  { w with recs := upd w.recs p (some { r with recovered := true }),
           tok := upd w.tok r.mint Tok.empty, cfg := upd w.cfg r.mint none }

/-- Satellite burn closes the mint only if the record still owns it (a recovered record's mint
    was already closed at reconcile and its address may have been reused). -/
def burnTok (w : W) (r : Rec) : Key → Tok :=
  if r.recovered = true then w.tok else upd w.tok r.mint Tok.empty

def burnCfg (w : W) (r : Rec) : Key → Option Cfg :=
  if r.recovered = true then w.cfg else upd w.cfg r.mint none

theorem burnTok_at {w : W} {r : Rec} {m : Key} (h : r.recovered = true ∨ r.mint ≠ m) :
    burnTok w r m = w.tok m ∧ burnCfg w r m = w.cfg m := by
  unfold burnTok burnCfg
  cases hr : r.recovered
  · rcases h with h | h
    · rw [hr] at h; cases h
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨upd_ne _ _ (Ne.symm h), upd_ne _ _ (Ne.symm h)⟩
  · simp

inductive Op where
  /-- Satellite MintPositionNft (port: creates portfolio `p` owned by `E`, mint `m`, ATA `a`). -/
  | mint (p m a s : Key)
  /-- Create token account `a` of mint `m` for owner `o` (`im` = ImmutableOwner; permissionless). -/
  | openAcct (m a o : Key) (im : Bool)
  /-- Token-2022 TransferChecked of a pinned NFT; runs the hook (gate + last_holder record).
      No signer in the model (over-approximation; Token-2022 enforces owner/delegate). -/
  | transfer (p m src dst : Key)
  /-- Token-2022 `SetAuthority(AccountOwner)` by the account owner `s` (no hook runs). -/
  | setOwner (m a o s : Key)
  /-- Token-2022 transfer of a NON-pinned mint (no hook of ours). -/
  | plainTransfer (m src dst : Key)
  /-- Direct `Execute` call with no transfer in flight: validates, records nothing. -/
  | spoofExec (p m : Key)
  /-- Token-2022 Burn by the account owner — does NOT invoke the hook. -/
  | directBurn (m a s : Key)
  /-- Satellite Burn (controller, empty portfolio, no pending receipt): closes record, mint and
      the portfolio (core CloseAccount as `E`). -/
  | burn (p a s : Key)
  /-- Permissionless ReconcileBurnedNft: supply 0 → rebind control to `lastHolder`. -/
  | reconcile (p : Key)
  /-- Satellite relay of core Op 7 for the controller (pays the controller). -/
  | relayWithdraw (p a s amt : Nat)
  /-- Satellite relay of core Op 17 for the controller: moves exactly this portfolio's receipt
      R → C and clears it. -/
  | claim (p a s : Nat)
  /-- Direct core Op 17 (`handleClaimResolved`, Program.lean:2162): PERMISSIONLESS (no signer, no
      owner check — Gemini P0-2). Credits this portfolio's own receipt R → C into its capital;
      nobody is paid, so permissionlessness moves nothing between users. -/
  | coreClaim (p : Key)
  /-- Core `sweepResolvedDust` (74d0e1ba Program.lean), run by Op 17 after the final claim:
      floor dust `R → I` (`toI`: insurance shares exist, or no reward recipient), else (no shares,
      reward recipient set) `R → F` and an orphan insurance balance `I → F` (the S bucket is gone
      upstream; the sink is now `totalRewards`). Modelled as a separate adversarially-timed step (an
      over-approximation of when it may run). The ONLY op that writes `I`. -/
  | sweep (dust : Nat) (toI : Bool) (orphan : Nat)
  /-- Core Op 6 (permissionless deposit of `amt > 0`; refused on a closed portfolio). -/
  | deposit (p amt : Nat)
  /-- Permissionless keeper progress: clears lock / stale / closing (never `resolved`). -/
  | crank (p : Key)
  /-- Adversarial core event (trades, liquidation, resolution): sets lock / stale / closing and
      flatness arbitrarily, may SET `resolved` together with a receipt `rc`. -/
  | coreEvent (p : Key) (f : Flags) (rc : Nat) (fl : Bool)
  /-- Unsolicited SPL donation to the core vault. -/
  | donate (d : Nat)
  /-- Adversary creates its own mint at a closed/unused address with its own authorities. -/
  | advMint (m a s : Key)
  /-- Mint-authority MintTo (only possible if the mint still has a mint authority). -/
  | advMintTo (m a : Key)

def step (c : Ctx) (md : Mode) (w : W) : Op → Option W
  | .mint p m a s =>
    if s ≠ c.E ∧ s ≠ 0 ∧ w.pfl p = none ∧ w.recs p = none ∧ w.cfg m = none then
      some { w with pfl := upd w.pfl p (some (Pfl.fresh c.E)),
                    recs := upd w.recs p (some ⟨m, s, false⟩),
                    tok := upd w.tok m (mintTok s a),
                    cfg := upd w.cfg m (some (pinned c)) }
    else none
  | .openAcct m a o im =>
    if w.cfg m ≠ none ∧ a ∉ (w.tok m).accts then
      some { w with tok := upd w.tok m (openTok (w.tok m) a o im) }
    else none
  | .transfer p m src dst =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if w.cfg m = some (pinned c) ∧ r.mint = m ∧ r.recovered = false ∧ gate pf.flags = true ∧
          src ∈ (w.tok m).accts ∧ dst ∈ (w.tok m).accts ∧ src ≠ dst ∧
          (w.tok m).init src = true ∧ (w.tok m).init dst = true ∧ (w.tok m).bal src = 1 ∧
          (w.tok m).owner src ≠ c.E ∧ (w.tok m).owner dst ≠ 0 ∧ (w.tok m).owner dst ≠ c.E ∧
          (w.tok m).immut dst = true then
        some { w with
          tok := upd w.tok m { (w.tok m) with
            bal := upd (upd (w.tok m).bal src 0) dst ((w.tok m).bal dst + 1) },
          recs := upd w.recs p (some { r with lastHolder := (w.tok m).owner dst }) }
      else none
    | _, _ => none
  | .setOwner m a o s =>
    if a ∈ (w.tok m).accts ∧ (w.tok m).owner a = s ∧ s ≠ c.E ∧ (w.tok m).immut a = false then
      some { w with tok := upd w.tok m { (w.tok m) with owner := upd (w.tok m).owner a o } }
    else none
  | .plainTransfer m src dst =>
    if w.cfg m ≠ none ∧ w.cfg m ≠ some (pinned c) ∧ src ∈ (w.tok m).accts ∧
        dst ∈ (w.tok m).accts ∧ src ≠ dst ∧ 1 ≤ (w.tok m).bal src then
      some { w with tok := upd w.tok m { (w.tok m) with
        bal := upd (upd (w.tok m).bal src ((w.tok m).bal src - 1)) dst ((w.tok m).bal dst + 1) } }
    else none
  | .spoofExec p m =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if w.cfg m = some (pinned c) ∧ r.mint = m ∧ r.recovered = false ∧ gate pf.flags = true then
        some w else none
    | _, _ => none
  | .directBurn m a s =>
    if a ∈ (w.tok m).accts ∧ (w.tok m).owner a = s ∧ s ≠ c.E ∧ 1 ≤ (w.tok m).bal a then
      some { w with tok := upd w.tok m { (w.tok m) with
        bal := upd (w.tok m).bal a ((w.tok m).bal a - 1) } }
    else none
  | .burn p a s =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if s ≠ c.E ∧ pf.owner = c.E ∧ pf.closed = false ∧ auth w r a s ∧ pf.capital = 0 ∧
          pf.flags.resolved = false ∧ pf.flat = true ∧ modeOk md pf.flags then
        some { w with pfl := upd w.pfl p (some { pf with closed := true }),
                      recs := upd w.recs p none, tok := burnTok w r, cfg := burnCfg w r }
      else none
    | _, _ => none
  | .reconcile p =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if r.recovered = false ∧ supply (w.tok r.mint) = 0 ∧ pf.closed = false ∧
          modeOk md pf.flags then
        some (reconciled w p r)
      else none
    | _, _ => none
  | .relayWithdraw p a s amt =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if s ≠ c.E ∧ pf.owner = c.E ∧ pf.closed = false ∧ auth w r a s ∧ op7Guard w.b pf amt ∧
          modeOk md pf.flags then
        some { w with pfl := upd w.pfl p (some { pf with capital := pf.capital - amt }),
                      b := { w.b with C := w.b.C - amt, V := w.b.V - amt, T := w.b.T - amt } }
      else none
    | _, _ => none
  | .claim p a s =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if s ≠ c.E ∧ pf.owner = c.E ∧ pf.closed = false ∧ auth w r a s ∧
          pf.flags.resolved = true ∧ pf.receipt ≤ w.b.R ∧ modeOk md pf.flags then
        some { w with
          pfl := upd w.pfl p (some { pf with capital := pf.capital + pf.receipt,
                                             flags := { pf.flags with resolved := false },
                                             receipt := 0 }),
          b := { w.b with R := w.b.R - pf.receipt, C := w.b.C + pf.receipt } }
      else none
    | _, _ => none
  | .coreClaim p =>
    match w.pfl p with
    | some pf =>
      if pf.closed = false ∧ pf.flags.resolved = true ∧ pf.receipt ≤ w.b.R ∧
          modeOk md pf.flags then
        some { w with
          pfl := upd w.pfl p (some { pf with capital := pf.capital + pf.receipt,
                                             flags := { pf.flags with resolved := false },
                                             receipt := 0 }),
          b := { w.b with R := w.b.R - pf.receipt, C := w.b.C + pf.receipt } }
      else none
    | none => none
  | .sweep dust toI orphan =>
    if dust ≤ w.b.R ∧ orphan ≤ w.b.I ∧ (toI = true → orphan = 0) then
      some { w with b := { w.b with R := w.b.R - dust,
                                    I := if toI = true then w.b.I + dust else w.b.I - orphan,
                                    F := if toI = true then w.b.F else w.b.F + dust + orphan } }
    else none
  | .deposit p amt =>
    match w.pfl p with
    | some pf =>
      if pf.closed = false ∧ 0 < amt then
        some { w with pfl := upd w.pfl p (some { pf with capital := pf.capital + amt }),
                      b := { w.b with C := w.b.C + amt, V := w.b.V + amt, T := w.b.T + amt } }
      else none
    | none => none
  | .crank p =>
    match w.pfl p with
    | some pf =>
      if pf.closed = false then
        some { w with pfl := upd w.pfl p (some { pf with
          flags := { pf.flags with liqLock := false, stale := false, closing := false } }) }
      else none
    | none => none
  | .coreEvent p f rc fl =>
    match w.pfl p with
    | some pf =>
      if pf.closed = false then
        some { w with pfl := upd w.pfl p (some { pf with
          flags := { f with resolved := pf.flags.resolved || f.resolved },
          receipt := if pf.flags.resolved = false ∧ f.resolved = true then rc else pf.receipt,
          flat := fl }) }
      else none
    | none => none
  | .donate d => some { w with b := { w.b with T := w.b.T + d } }
  | .advMint m a s =>
    if w.cfg m = none ∧ s ≠ c.E then
      some { w with tok := upd w.tok m (mintTok s a),
                    cfg := upd w.cfg m (some ⟨s, some s, some s, s, s, some s⟩) }
    else none
  | .advMintTo m a =>
    match w.cfg m with
    | some cf =>
      if cf.mintAuth ≠ none ∧ a ∈ (w.tok m).accts then
        some { w with tok := upd w.tok m { (w.tok m) with
          bal := upd (w.tok m).bal a ((w.tok m).bal a + 1) } }
      else none
    | none => none

/-- Run a list of ops; `none` as soon as one reverts. -/
def run (c : Ctx) (md : Mode) : W → List Op → Option W
  | w, [] => some w
  | w, op :: ops =>
    match step c md w op with
    | none => none
    | some w' => run c md w' ops

/-! ===========================================================================
    Step specifications (what a successful step implies)
    =========================================================================== -/

section Specs
variable {c : Ctx} {md : Mode} {w w' : W}

theorem mint_spec {p m a s : Key} (h : step c md w (.mint p m a s) = some w') :
    (s ≠ c.E ∧ s ≠ 0 ∧ w.pfl p = none ∧ w.recs p = none ∧ w.cfg m = none) ∧
    w' = { w with pfl := upd w.pfl p (some (Pfl.fresh c.E)),
                  recs := upd w.recs p (some ⟨m, s, false⟩),
                  tok := upd w.tok m (mintTok s a),
                  cfg := upd w.cfg m (some (pinned c)) } := by
  simp only [step] at h
  split at h
  · rename_i hg; exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem openAcct_spec {m a o : Key} {im : Bool} (h : step c md w (.openAcct m a o im) = some w') :
    (w.cfg m ≠ none ∧ a ∉ (w.tok m).accts) ∧
    w' = { w with tok := upd w.tok m (openTok (w.tok m) a o im) } := by
  simp only [step] at h
  split at h
  · rename_i hg; exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem transfer_spec {p m src dst : Key} (h : step c md w (.transfer p m src dst) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      (w.cfg m = some (pinned c) ∧ r.mint = m ∧ r.recovered = false ∧ gate pf.flags = true ∧
      src ∈ (w.tok m).accts ∧ dst ∈ (w.tok m).accts ∧ src ≠ dst ∧
      (w.tok m).init src = true ∧ (w.tok m).init dst = true ∧ (w.tok m).bal src = 1 ∧
      (w.tok m).owner src ≠ c.E ∧ (w.tok m).owner dst ≠ 0 ∧ (w.tok m).owner dst ≠ c.E ∧
      (w.tok m).immut dst = true) ∧
      w' = { w with
          tok := upd w.tok m { (w.tok m) with
            bal := upd (upd (w.tok m).bal src 0) dst ((w.tok m).bal dst + 1) },
          recs := upd w.recs p (some { r with lastHolder := (w.tok m).owner dst }) } := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg; exact ⟨r, pf, hr, hp, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem setOwner_spec {m a o s : Key} (h : step c md w (.setOwner m a o s) = some w') :
    (a ∈ (w.tok m).accts ∧ (w.tok m).owner a = s ∧ s ≠ c.E ∧ (w.tok m).immut a = false) ∧
    w' = { w with tok := upd w.tok m { (w.tok m) with owner := upd (w.tok m).owner a o } } := by
  simp only [step] at h
  split at h
  · rename_i hg; exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem plainTransfer_spec {m src dst : Key} (h : step c md w (.plainTransfer m src dst) = some w') :
    (w.cfg m ≠ none ∧ w.cfg m ≠ some (pinned c) ∧ src ∈ (w.tok m).accts ∧
    dst ∈ (w.tok m).accts ∧ src ≠ dst ∧ 1 ≤ (w.tok m).bal src) ∧
    w' = { w with tok := upd w.tok m { (w.tok m) with
      bal := upd (upd (w.tok m).bal src ((w.tok m).bal src - 1)) dst ((w.tok m).bal dst + 1) } } := by
  simp only [step] at h
  split at h
  · rename_i hg; exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem spoofExec_spec {p m : Key} (h : step c md w (.spoofExec p m) = some w') : w' = w := by
  simp only [step] at h
  split at h
  · split at h
    · exact (Option.some.inj h).symm
    · cases h
  · cases h

theorem directBurn_spec {m a s : Key} (h : step c md w (.directBurn m a s) = some w') :
    (a ∈ (w.tok m).accts ∧ (w.tok m).owner a = s ∧ s ≠ c.E ∧ 1 ≤ (w.tok m).bal a) ∧
    w' = { w with tok := upd w.tok m { (w.tok m) with
        bal := upd (w.tok m).bal a ((w.tok m).bal a - 1) } } := by
  simp only [step] at h
  split at h
  · rename_i hg; exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem burn_spec {p a s : Key} (h : step c md w (.burn p a s) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      (s ≠ c.E ∧ pf.owner = c.E ∧ pf.closed = false ∧ auth w r a s ∧ pf.capital = 0 ∧
        pf.flags.resolved = false ∧ pf.flat = true ∧ modeOk md pf.flags) ∧
      w' = { w with pfl := upd w.pfl p (some { pf with closed := true }),
                    recs := upd w.recs p none, tok := burnTok w r, cfg := burnCfg w r } := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg; exact ⟨r, pf, hr, hp, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem reconcile_spec {p : Key} (h : step c md w (.reconcile p) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      (r.recovered = false ∧ supply (w.tok r.mint) = 0 ∧ pf.closed = false ∧
        modeOk md pf.flags) ∧
      w' = reconciled w p r := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg; exact ⟨r, pf, hr, hp, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem relayWithdraw_spec {p a s : Key} {amt : Nat}
    (h : step c md w (.relayWithdraw p a s amt) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      (s ≠ c.E ∧ pf.owner = c.E ∧ pf.closed = false ∧ auth w r a s ∧ op7Guard w.b pf amt ∧
        modeOk md pf.flags) ∧
      w' = { w with pfl := upd w.pfl p (some { pf with capital := pf.capital - amt }),
                    b := { w.b with C := w.b.C - amt, V := w.b.V - amt, T := w.b.T - amt } } := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg; exact ⟨r, pf, hr, hp, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem claim_spec {p a s : Key} (h : step c md w (.claim p a s) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      (s ≠ c.E ∧ pf.owner = c.E ∧ pf.closed = false ∧ auth w r a s ∧
        pf.flags.resolved = true ∧ pf.receipt ≤ w.b.R ∧ modeOk md pf.flags) ∧
      w' = { w with
          pfl := upd w.pfl p (some { pf with capital := pf.capital + pf.receipt,
                                             flags := { pf.flags with resolved := false },
                                             receipt := 0 }),
          b := { w.b with R := w.b.R - pf.receipt, C := w.b.C + pf.receipt } } := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg; exact ⟨r, pf, hr, hp, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem coreClaim_spec {p : Key} (h : step c md w (.coreClaim p) = some w') :
    ∃ pf, w.pfl p = some pf ∧
      (pf.closed = false ∧ pf.flags.resolved = true ∧ pf.receipt ≤ w.b.R ∧ modeOk md pf.flags) ∧
      w' = { w with
          pfl := upd w.pfl p (some { pf with capital := pf.capital + pf.receipt,
                                             flags := { pf.flags with resolved := false },
                                             receipt := 0 }),
          b := { w.b with R := w.b.R - pf.receipt, C := w.b.C + pf.receipt } } := by
  simp only [step] at h
  split at h
  · rename_i pf hp
    split at h
    · rename_i hg; exact ⟨pf, hp, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem sweep_spec {dust orphan : Nat} {toI : Bool} (h : step c md w (.sweep dust toI orphan) = some w') :
    (dust ≤ w.b.R ∧ orphan ≤ w.b.I ∧ (toI = true → orphan = 0)) ∧
    w' = { w with b := { w.b with R := w.b.R - dust,
                                  I := if toI = true then w.b.I + dust else w.b.I - orphan,
                                  F := if toI = true then w.b.F else w.b.F + dust + orphan } } := by
  simp only [step] at h
  split at h
  · rename_i hg; exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem deposit_spec {p : Key} {amt : Nat} (h : step c md w (.deposit p amt) = some w') :
    ∃ pf, w.pfl p = some pf ∧ (pf.closed = false ∧ 0 < amt) ∧
      w' = { w with pfl := upd w.pfl p (some { pf with capital := pf.capital + amt }),
                    b := { w.b with C := w.b.C + amt, V := w.b.V + amt, T := w.b.T + amt } } := by
  simp only [step] at h
  split at h
  · rename_i pf hp
    split at h
    · rename_i hg; exact ⟨pf, hp, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem crank_spec {p : Key} (h : step c md w (.crank p) = some w') :
    ∃ pf, w.pfl p = some pf ∧ pf.closed = false ∧
      w' = { w with pfl := upd w.pfl p (some { pf with
        flags := { pf.flags with liqLock := false, stale := false, closing := false } }) } := by
  simp only [step] at h
  split at h
  · rename_i pf hp
    split at h
    · rename_i hg; exact ⟨pf, hp, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem coreEvent_spec {p : Key} {f : Flags} {rc : Nat} {fl : Bool}
    (h : step c md w (.coreEvent p f rc fl) = some w') :
    ∃ pf, w.pfl p = some pf ∧ pf.closed = false ∧
      w' = { w with pfl := upd w.pfl p (some { pf with
        flags := { f with resolved := pf.flags.resolved || f.resolved },
        receipt := if pf.flags.resolved = false ∧ f.resolved = true then rc else pf.receipt,
        flat := fl }) } := by
  simp only [step] at h
  split at h
  · rename_i pf hp
    split at h
    · rename_i hg; exact ⟨pf, hp, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem donate_spec {d : Nat} (h : step c md w (.donate d) = some w') :
    w' = { w with b := { w.b with T := w.b.T + d } } := by
  simp only [step] at h
  exact (Option.some.inj h).symm

theorem advMint_spec {m a s : Key} (h : step c md w (.advMint m a s) = some w') :
    (w.cfg m = none ∧ s ≠ c.E) ∧
    w' = { w with tok := upd w.tok m (mintTok s a),
                  cfg := upd w.cfg m (some ⟨s, some s, some s, s, s, some s⟩) } := by
  simp only [step] at h
  split at h
  · rename_i hg; exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem advMintTo_spec {m a : Key} (h : step c md w (.advMintTo m a) = some w') :
    ∃ cf, w.cfg m = some cf ∧ (cf.mintAuth ≠ none ∧ a ∈ (w.tok m).accts) ∧
      w' = { w with tok := upd w.tok m { (w.tok m) with
          bal := upd (w.tok m).bal a ((w.tok m).bal a + 1) } } := by
  simp only [step] at h
  split at h
  · rename_i cf hc
    split at h
    · rename_i hg; exact ⟨cf, hc, hg, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- Shape of every step on the portfolio map: unchanged, or one portfolio `q` rewritten, where
    either `q` was fresh (mint) or `q` was OPEN and keeps its owner. -/
theorem step_pfl_shape {op : Op} (h : step c md w op = some w') :
    w'.pfl = w.pfl ∨ ∃ q v, w'.pfl = upd w.pfl q (some v) ∧
      (w.pfl q = none ∨ ∃ pf0, w.pfl q = some pf0 ∧ pf0.closed = false ∧ v.owner = pf0.owner) := by
  cases op with
  | mint p m a s =>
    obtain ⟨⟨_, _, hpn, _⟩, rfl⟩ := mint_spec h; exact Or.inr ⟨p, _, rfl, Or.inl hpn⟩
  | openAcct m a o im => obtain ⟨_, rfl⟩ := openAcct_spec h; exact Or.inl rfl
  | transfer p m src dst => obtain ⟨_, _, _, _, _, rfl⟩ := transfer_spec h; exact Or.inl rfl
  | setOwner m a o s => obtain ⟨_, rfl⟩ := setOwner_spec h; exact Or.inl rfl
  | plainTransfer m src dst => obtain ⟨_, rfl⟩ := plainTransfer_spec h; exact Or.inl rfl
  | spoofExec p m => rw [spoofExec_spec h]; exact Or.inl rfl
  | directBurn m a s => obtain ⟨_, rfl⟩ := directBurn_spec h; exact Or.inl rfl
  | burn p a s =>
    obtain ⟨_, pf, _, hp, ⟨_, _, hcl, _⟩, rfl⟩ := burn_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨pf, hp, hcl, rfl⟩⟩
  | reconcile p => obtain ⟨_, _, _, _, _, rfl⟩ := reconcile_spec h; exact Or.inl rfl
  | relayWithdraw p a s amt =>
    obtain ⟨_, pf, _, hp, ⟨_, _, hcl, _⟩, rfl⟩ := relayWithdraw_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨pf, hp, hcl, rfl⟩⟩
  | claim p a s =>
    obtain ⟨_, pf, _, hp, ⟨_, _, hcl, _⟩, rfl⟩ := claim_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨pf, hp, hcl, rfl⟩⟩
  | coreClaim p =>
    obtain ⟨pf, hp, ⟨hcl, _⟩, rfl⟩ := coreClaim_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨pf, hp, hcl, rfl⟩⟩
  | sweep dust toI orphan => obtain ⟨_, rfl⟩ := sweep_spec h; exact Or.inl rfl
  | deposit p amt =>
    obtain ⟨pf, hp, ⟨hcl, _⟩, rfl⟩ := deposit_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨pf, hp, hcl, rfl⟩⟩
  | crank p =>
    obtain ⟨pf, hp, hcl, rfl⟩ := crank_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨pf, hp, hcl, rfl⟩⟩
  | coreEvent p f rc fl =>
    obtain ⟨pf, hp, hcl, rfl⟩ := coreEvent_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨pf, hp, hcl, rfl⟩⟩
  | donate d => rw [donate_spec h]; exact Or.inl rfl
  | advMint m a s => obtain ⟨_, rfl⟩ := advMint_spec h; exact Or.inl rfl
  | advMintTo m a => obtain ⟨_, _, _, rfl⟩ := advMintTo_spec h; exact Or.inl rfl

/-- Shape of every step on the record map: unchanged, or one record `q` rewritten, where either
    `q`'s portfolio was fresh (mint), or `q`'s record was live and NOT recovered (transfer,
    reconcile), or the record is cleared (burn). A recovered record is only ever cleared. -/
theorem step_recs_shape {op : Op} (h : step c md w op = some w') :
    w'.recs = w.recs ∨ ∃ q v, w'.recs = upd w.recs q v ∧
      (w.pfl q = none ∨ ∃ r, w.recs q = some r ∧ (v = none ∨ r.recovered = false)) := by
  cases op with
  | mint p m a s =>
    obtain ⟨⟨_, _, hpn, _⟩, rfl⟩ := mint_spec h; exact Or.inr ⟨p, _, rfl, Or.inl hpn⟩
  | openAcct m a o im => obtain ⟨_, rfl⟩ := openAcct_spec h; exact Or.inl rfl
  | transfer p m src dst =>
    obtain ⟨r, _, hr, _, ⟨_, _, hrec, _⟩, rfl⟩ := transfer_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨r, hr, Or.inr hrec⟩⟩
  | setOwner m a o s => obtain ⟨_, rfl⟩ := setOwner_spec h; exact Or.inl rfl
  | plainTransfer m src dst => obtain ⟨_, rfl⟩ := plainTransfer_spec h; exact Or.inl rfl
  | spoofExec p m => rw [spoofExec_spec h]; exact Or.inl rfl
  | directBurn m a s => obtain ⟨_, rfl⟩ := directBurn_spec h; exact Or.inl rfl
  | burn p a s =>
    obtain ⟨r, _, hr, _, _, rfl⟩ := burn_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨r, hr, Or.inl rfl⟩⟩
  | reconcile p =>
    obtain ⟨r, _, hr, _, ⟨hrec, _⟩, rfl⟩ := reconcile_spec h
    exact Or.inr ⟨p, _, rfl, Or.inr ⟨r, hr, Or.inr hrec⟩⟩
  | relayWithdraw p a s amt => obtain ⟨_, _, _, _, _, rfl⟩ := relayWithdraw_spec h; exact Or.inl rfl
  | claim p a s => obtain ⟨_, _, _, _, _, rfl⟩ := claim_spec h; exact Or.inl rfl
  | coreClaim p => obtain ⟨_, _, _, rfl⟩ := coreClaim_spec h; exact Or.inl rfl
  | sweep dust toI orphan => obtain ⟨_, rfl⟩ := sweep_spec h; exact Or.inl rfl
  | deposit p amt => obtain ⟨_, _, _, rfl⟩ := deposit_spec h; exact Or.inl rfl
  | crank p => obtain ⟨_, _, _, rfl⟩ := crank_spec h; exact Or.inl rfl
  | coreEvent p f rc fl => obtain ⟨_, _, _, rfl⟩ := coreEvent_spec h; exact Or.inl rfl
  | donate d => rw [donate_spec h]; exact Or.inl rfl
  | advMint m a s => obtain ⟨_, rfl⟩ := advMint_spec h; exact Or.inl rfl
  | advMintTo m a => obtain ⟨_, _, _, rfl⟩ := advMintTo_spec h; exact Or.inl rfl

end Specs

/-! ===========================================================================
    PART B — transfer: supply, holder move, core frame, atomicity, spoofing
    =========================================================================== -/

theorem sum_upd2 (l : List Key) (f : Key → Nat) {k1 k2 : Key} (v1 v2 : Nat) (hnd : l.Nodup)
    (h1 : k1 ∈ l) (h2 : k2 ∈ l) (hne : k1 ≠ k2) :
    (l.map (upd (upd f k1 v1) k2 v2)).sum + f k1 + f k2 = (l.map f).sum + v1 + v2 := by
  have A := sum_map_upd_mem l (upd f k1 v1) v2 hnd h2
  have B := sum_map_upd_mem l f v1 hnd h1
  rw [upd_ne f v1 (Ne.symm hne)] at A
  omega

section TransferThms
variable {c : Ctx} {md : Mode} {w w' : W}

/-- **B2** A transfer preserves the supply of every mint. -/
theorem transfer_preserves_supply {p m src dst : Key} (hnd : (w.tok m).accts.Nodup)
    (h : step c md w (.transfer p m src dst) = some w') :
    ∀ m', supply (w'.tok m') = supply (w.tok m') := by
  obtain ⟨r, pf, _, _, ⟨_, _, _, _, hsrc, hdst, hne, _⟩, rfl⟩ := transfer_spec h
  intro m'
  by_cases hm : m' = m
  · subst hm
    simp only [upd_same, supply]
    have := sum_upd2 (w.tok m').accts (w.tok m').bal 0 ((w.tok m').bal dst + 1) hnd hsrc hdst hne
    omega
  · simp only [upd_ne _ _ hm]

/-- **B3** After a transfer the destination account holds the NFT and the source is empty
    (given the ledger shape `Bound` guarantees: no duplicate accounts, supply ≤ 1). -/
theorem transfer_moves_holder {p m src dst : Key} (hnd : (w.tok m).accts.Nodup)
    (hs : supply (w.tok m) ≤ 1) (h : step c md w (.transfer p m src dst) = some w') :
    holds w' m dst ((w.tok m).owner dst) ∧ (w'.tok m).bal src = 0 := by
  obtain ⟨r, pf, _, _, ⟨_, _, _, _, hsrc, hdst, hne, _, hid, hb, _⟩, rfl⟩ := transfer_spec h
  have h2 := two_le_sum (w.tok m).accts (w.tok m).bal hnd hsrc hdst hne
  unfold supply at hs
  have hd0 : (w.tok m).bal dst = 0 := by omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [upd_same] using hdst
  · simp only [upd_same]
  · simpa only [upd_same] using hid
  · simp only [upd_same, hd0]
  · simp only [upd_same]
    rw [upd_ne _ _ hne, upd_same]

/-- **B4** A transfer never changes the core buckets (C, I, R, F, V, T) nor any portfolio
    (in particular the escrow owner `E` stays). -/
theorem transfer_core_frame {p m src dst : Key}
    (h : step c md w (.transfer p m src dst) = some w') : w'.b = w.b ∧ w'.pfl = w.pfl := by
  obtain ⟨r, pf, _, _, _, rfl⟩ := transfer_spec h
  exact ⟨rfl, rfl⟩

/-- **B5** Hook rejection is atomic: if the gate fails, the whole transfer reverts. -/
theorem transfer_atomic_on_gate {p m src dst : Key} {pf : Pfl} (hp : w.pfl p = some pf)
    (hg : gate pf.flags = false) : step c md w (.transfer p m src dst) = none := by
  cases hs : step c md w (.transfer p m src dst) with
  | none => rfl
  | some w' =>
    obtain ⟨r, pf', _, hp', ⟨_, _, _, hg', _⟩, _⟩ := transfer_spec hs
    rw [hp] at hp'; cases hp'; rw [hg] at hg'; cases hg'

/-- **B5' (M12 hook hardening)** The hook refuses a destination without ImmutableOwner. -/
theorem transfer_needs_immutable_dst {p m src dst : Key} (hi : (w.tok m).immut dst = false) :
    step c md w (.transfer p m src dst) = none := by
  cases hs : step c md w (.transfer p m src dst) with
  | none => rfl
  | some w' =>
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hi'⟩, _⟩ := transfer_spec hs
    rw [hi] at hi'; cases hi'

/-- **B6** A direct `Execute` with no transfer in flight changes nothing (no last-holder forgery). -/
theorem spoof_exec_no_effect {p m : Key} (h : step c md w (.spoofExec p m) = some w') : w' = w :=
  spoofExec_spec h

end TransferThms

/-! ===========================================================================
    PART C — conservation and insurance
    =========================================================================== -/

section Conservation
variable {c : Ctx} {md : Mode} {w w' : W}

/-- The only op that writes `I`: the core dust sweep of the final Op 17 claim (Gemini P0-2). -/
def Op.writesI : Op → Bool
  | .sweep _ _ _ => true
  | _ => false

/-- Ops issued by the satellite / NFT program itself (its instructions, its hook, and its relays
    of core ops signed as `E`). Direct core ops (`coreClaim`, `sweep`, `deposit`, `crank`,
    `coreEvent`, `donate`) and Token-2022 / adversary ops are not satellite ops. -/
def Op.sat : Op → Bool
  | .mint _ _ _ _ | .transfer _ _ _ _ | .spoofExec _ _ | .burn _ _ _ | .reconcile _
  | .relayWithdraw _ _ _ _ | .claim _ _ _ => true
  | _ => false

/-- **C1 + C4 (corrected, Gemini P0-2)** Every step preserves `C + I + R + F = V ∧ V ≤ T`, and
    every step other than the core dust sweep leaves `I` unchanged. (The pre-review form "no step
    changes I" was a frame fact of a model that omitted compiled Op 17's `sweepResolvedDust`;
    narrowed for truth, see the STATEMENTS log. On the old op set the statement is unchanged.) -/
theorem step_conservation {op : Op} (hI : Inv w.b) (h : step c md w op = some w') :
    Inv w'.b ∧ (op.writesI = false → w'.b.I = w.b.I) := by
  unfold Inv at *
  cases op with
  | sweep dust toI orphan =>
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := sweep_spec h
    refine ⟨?_, fun hw => by simp [Op.writesI] at hw⟩
    cases toI
    · simp only [Bool.false_eq_true, ite_false]; constructor <;> omega
    · simp only [ite_true]; constructor <;> omega
  | coreClaim p =>
    obtain ⟨pf, _, ⟨_, _, hx, _⟩, rfl⟩ := coreClaim_spec h
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, fun _ => rfl⟩
  | mint p m a s => obtain ⟨_, rfl⟩ := mint_spec h; exact ⟨hI, fun _ => rfl⟩
  | openAcct m a o im => obtain ⟨_, rfl⟩ := openAcct_spec h; exact ⟨hI, fun _ => rfl⟩
  | transfer p m src dst => obtain ⟨_, _, _, _, _, rfl⟩ := transfer_spec h; exact ⟨hI, fun _ => rfl⟩
  | setOwner m a o s => obtain ⟨_, rfl⟩ := setOwner_spec h; exact ⟨hI, fun _ => rfl⟩
  | plainTransfer m src dst => obtain ⟨_, rfl⟩ := plainTransfer_spec h; exact ⟨hI, fun _ => rfl⟩
  | spoofExec p m => rw [spoofExec_spec h]; exact ⟨hI, fun _ => rfl⟩
  | directBurn m a s => obtain ⟨_, rfl⟩ := directBurn_spec h; exact ⟨hI, fun _ => rfl⟩
  | burn p a s => obtain ⟨_, _, _, _, _, rfl⟩ := burn_spec h; exact ⟨hI, fun _ => rfl⟩
  | reconcile p => obtain ⟨_, _, _, _, _, rfl⟩ := reconcile_spec h; exact ⟨hI, fun _ => rfl⟩
  | relayWithdraw p a s amt =>
    obtain ⟨_, pf, _, _, ⟨_, _, _, _, ⟨_, h1, h2, h3, h4⟩, _⟩, rfl⟩ := relayWithdraw_spec h
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, fun _ => rfl⟩
  | claim p a s =>
    obtain ⟨_, pf, _, _, ⟨_, _, _, _, _, hx, _⟩, rfl⟩ := claim_spec h
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, fun _ => rfl⟩
  | deposit p amt =>
    obtain ⟨pf, _, ⟨_, _⟩, rfl⟩ := deposit_spec h
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, fun _ => rfl⟩
  | crank p => obtain ⟨_, _, _, rfl⟩ := crank_spec h; exact ⟨hI, fun _ => rfl⟩
  | coreEvent p f rc fl => obtain ⟨_, _, _, rfl⟩ := coreEvent_spec h; exact ⟨hI, fun _ => rfl⟩
  | donate d =>
    rw [donate_spec h]; exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, fun _ => rfl⟩
  | advMint m a s => obtain ⟨_, rfl⟩ := advMint_spec h; exact ⟨hI, fun _ => rfl⟩
  | advMintTo m a => obtain ⟨_, _, _, rfl⟩ := advMintTo_spec h; exact ⟨hI, fun _ => rfl⟩

/-- **C2** Conservation along any run; `I` unchanged along any run without a core dust sweep. -/
theorem run_conservation {ops : List Op} (hI : Inv w.b) (h : run c md w ops = some w') :
    Inv w'.b ∧ ((∀ op ∈ ops, op.writesI = false) → w'.b.I = w.b.I) := by
  induction ops generalizing w with
  | nil => simp only [run] at h; cases h; exact ⟨hI, fun _ => rfl⟩
  | cons op ops ih =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i w1 h1
      have ⟨hI1, hEq1⟩ := step_conservation hI h1
      have ⟨hI2, hEq2⟩ := ih hI1 h
      exact ⟨hI2, fun hall => (hEq2 fun o ho => hall o (List.mem_cons_of_mem _ ho)).trans
        (hEq1 (hall op (List.mem_cons_self ..)))⟩

/-- **C4 (satellite content, Gemini P0-2)** No satellite op (instruction, hook, or relay as `E`)
    ever changes `I`. With S2 (the satellite never CPIs Op 9 `WithdrawInsurance`, and every core
    CPI it issues is a verified `Program.dispatch` step) this is the satellite's whole insurance
    obligation: `I` moves only through compiled core steps, which inherit `Spec.ChainDexConserved`
    and the receipt-share bound of `Promises.ChainGlobalInv` (`PercolatorAgaveTrace.preserves_globalInv`). -/
theorem sat_ops_keep_I {op : Op} (hs : op.sat = true) (hI : Inv w.b)
    (h : step c md w op = some w') : w'.b.I = w.b.I :=
  (step_conservation hI h).2 (by cases op <;> simp_all [Op.sat, Op.writesI])

/-- **C4' (insurance entitlement under the core dust sweep)** The sweep either ADDS the dust to `I`
    (insurance shares exist, or no reward recipient) and leaves `F`, or (no insurance shares,
    reward recipient set) moves dust and an orphan insurance balance to `F`: `I` decreases only in
    that branch, and exactly what leaves `I` lands in `F` (compiled `sweepResolvedDust`, 74d0e1ba;
    before 74d0e1ba the sink was the deleted S bucket). -/
theorem sweep_insurance {dust orphan : Nat} {toI : Bool}
    (h : step c md w (.sweep dust toI orphan) = some w') :
    w'.b.C = w.b.C ∧ w'.b.R = w.b.R - dust ∧
    (toI = true → w'.b.I = w.b.I + dust ∧ w'.b.F = w.b.F) ∧
    (toI = false → w'.b.I = w.b.I - orphan ∧ w'.b.F = w.b.F + dust + orphan ∧ orphan ≤ w.b.I) := by
  obtain ⟨⟨_, h2, _⟩, rfl⟩ := sweep_spec h
  refine ⟨rfl, rfl, fun ht => ?_, fun hf => ?_⟩
  · subst ht; simp
  · subst hf; simp [h2]

/-- The ops that move money (all others are bucket-identities). Reconcile is no longer one:
    it rebinds control and moves nothing. -/
def Op.money : Op → Bool
  | .relayWithdraw _ _ _ _ | .claim _ _ _ | .coreClaim _ | .sweep _ _ _ | .deposit _ _
  | .donate _ => true
  | _ => false

/-- **C3** Every non-money NFT op (mint, transfers, owner change, spoof, burns, reconcile, flags,
    adversarial mints) leaves all of C, I, R, F, V, T unchanged. -/
theorem nonmoney_ops_frame {op : Op} (hm : op.money = false) (h : step c md w op = some w') :
    w'.b = w.b := by
  cases op with
  | mint p m a s => obtain ⟨_, rfl⟩ := mint_spec h; rfl
  | openAcct m a o im => obtain ⟨_, rfl⟩ := openAcct_spec h; rfl
  | transfer p m src dst => exact (transfer_core_frame h).1
  | setOwner m a o s => obtain ⟨_, rfl⟩ := setOwner_spec h; rfl
  | plainTransfer m src dst => obtain ⟨_, rfl⟩ := plainTransfer_spec h; rfl
  | spoofExec p m => rw [spoofExec_spec h]
  | directBurn m a s => obtain ⟨_, rfl⟩ := directBurn_spec h; rfl
  | burn p a s => obtain ⟨_, _, _, _, _, rfl⟩ := burn_spec h; rfl
  | reconcile p => obtain ⟨_, _, _, _, _, rfl⟩ := reconcile_spec h; rfl
  | crank p => obtain ⟨_, _, _, rfl⟩ := crank_spec h; rfl
  | coreEvent p f rc fl => obtain ⟨_, _, _, rfl⟩ := coreEvent_spec h; rfl
  | advMint m a s => obtain ⟨_, rfl⟩ := advMint_spec h; rfl
  | advMintTo m a => obtain ⟨_, _, _, rfl⟩ := advMintTo_spec h; rfl
  | relayWithdraw _ _ _ _ | claim _ _ _ | coreClaim _ | sweep _ _ _ | deposit _ _ | donate _ =>
    simp [Op.money] at hm

/-- **F-6 / G1-R** A claim moves EXACTLY this portfolio's own receipt from R to its capital and
    clears it; every other portfolio is untouched (no portfolio can draw another's entitlement
    or the global R). -/
theorem claim_moves_own_receipt {p a s : Key} (h : step c md w (.claim p a s) = some w') :
    ∃ pf, w.pfl p = some pf ∧ pf.flags.resolved = true ∧ pf.receipt ≤ w.b.R ∧
      w'.b = { w.b with R := w.b.R - pf.receipt, C := w.b.C + pf.receipt } ∧
      w'.pfl p = some { pf with capital := pf.capital + pf.receipt,
                                flags := { pf.flags with resolved := false }, receipt := 0 } ∧
      ∀ q, q ≠ p → w'.pfl q = w.pfl q := by
  obtain ⟨_, pf, _, hp, ⟨_, _, _, _, hres, hx, _⟩, rfl⟩ := claim_spec h
  exact ⟨pf, hp, hres, hx, rfl, upd_same _ _ _, fun q hq => upd_ne _ _ hq⟩

/-- **C6' (direct core Op 17, permissionless — Gemini P0-2)** Anyone may run core Op 17 on `p`,
    but it credits EXACTLY `p`'s own receipt into `p`'s own capital (R → C) and touches no other
    portfolio: permissionless claiming pays nobody and moves no other user's entitlement. (The
    compiled Op 17's trailing `sweepResolvedDust` is the separate `sweep` step, C4'.) -/
theorem coreClaim_moves_own_receipt {p : Key} (h : step c md w (.coreClaim p) = some w') :
    ∃ pf, w.pfl p = some pf ∧ pf.flags.resolved = true ∧ pf.receipt ≤ w.b.R ∧
      w'.b = { w.b with R := w.b.R - pf.receipt, C := w.b.C + pf.receipt } ∧
      w'.pfl p = some { pf with capital := pf.capital + pf.receipt,
                                flags := { pf.flags with resolved := false }, receipt := 0 } ∧
      w'.recs = w.recs ∧ ∀ q, q ≠ p → w'.pfl q = w.pfl q := by
  obtain ⟨pf, hp, ⟨_, hres, hx, _⟩, rfl⟩ := coreClaim_spec h
  exact ⟨pf, hp, hres, hx, rfl, upd_same _ _ _, rfl, fun q hq => upd_ne _ _ hq⟩

end Conservation

/-! ===========================================================================
    PART D — exit liveness (hook-free) and the hook-in-exit-path brick
    =========================================================================== -/

theorem gate_false_of_resolved {f : Flags} (h : f.resolved = true) : gate f = false := by
  simp [gate, h]

theorem modeOk_hookInPath_iff (f : Flags) : modeOk .hookInPath f ↔ gate f = true := by
  simp [modeOk]

section Liveness
variable {c : Ctx} {w : W}

/-- **D1 (core form)** Hook-free exit: the controller of an escrowed open portfolio can relay
    ANY amount Op 7's guard allows, whatever the gate flags are. The NFT layer adds exactly the
    control check — no hook verdict, no transfer gate. -/
theorem relayWithdraw_hookFree_eq {p a s : Key} {amt : Nat} {r : Rec} {pf : Pfl}
    (hr : w.recs p = some r) (hp : w.pfl p = some pf) (hown : pf.owner = c.E)
    (hcl : pf.closed = false) (hh : auth w r a s) (hs : s ≠ c.E) (hok : op7Guard w.b pf amt) :
    step c .hookFree w (.relayWithdraw p a s amt) =
      some { w with pfl := upd w.pfl p (some { pf with capital := pf.capital - amt }),
                    b := { w.b with C := w.b.C - amt, V := w.b.V - amt, T := w.b.T - amt } } := by
  simp only [step, hr, hp]
  rw [ite_eq_left ⟨hs, hown, hcl, hh, hok, Or.inl rfl⟩]

/-- Replace the gate flags of portfolio `p`. -/
def setFlags (w : W) (p : Key) (f : Flags) : W :=
  { w with pfl := upd w.pfl p ((w.pfl p).map fun pf => { pf with flags := f }) }

/-- The observable outcome of an exit step at `p`: buckets and `p`'s capital. -/
def exitObs (p : Key) (w : W) : Buckets × Option Nat := (w.b, (w.pfl p).map Pfl.capital)

/-- **D2** In the hook-free design the relayed withdraw does not read the gate flags at all:
    its outcome on the buckets AND on `p`'s capital is identical for every flag value. -/
theorem exit_gate_independent {p a s : Key} {amt : Nat} (f : Flags) :
    (step c .hookFree w (.relayWithdraw p a s amt)).map (exitObs p) =
      (step c .hookFree (setFlags w p f) (.relayWithdraw p a s amt)).map (exitObs p) := by
  cases hr : w.recs p with
  | none => simp [step, setFlags, hr]
  | some r =>
    cases hp : w.pfl p with
    | none => simp [step, setFlags, hr, hp, upd]
    | some pf =>
      have hh : auth (setFlags w p f) r a s ↔ auth w r a s := Iff.rfl
      simp only [step, setFlags, hr, hp, upd_same, Option.map_some]
      by_cases g : s ≠ c.E ∧ pf.owner = c.E ∧ pf.closed = false ∧ auth w r a s ∧
          op7Guard w.b pf amt
      · rw [ite_eq_left ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2, Or.inl rfl⟩,
            ite_eq_left ⟨g.1, g.2.1, g.2.2.1, hh.2 g.2.2.2.1, g.2.2.2.2, Or.inl rfl⟩]
        simp [exitObs]
      · rw [ite_eq_right (fun h' => g ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩),
            ite_eq_right (fun h' => g ⟨h'.1, h'.2.1, h'.2.2.1, hh.1 h'.2.2.2.1, h'.2.2.2.2.1⟩)]

/-- **D2 (reconcile)** The permissionless reconcile never reads the gate flags either (it moves
    no money and leaves `p`'s capital; it rebinds the record identically). -/
theorem reconcile_gate_independent {p : Key} (f : Flags) :
    (step c .hookFree w (.reconcile p)).map (fun w' => (exitObs p w', w'.recs p)) =
      (step c .hookFree (setFlags w p f) (.reconcile p)).map (fun w' => (exitObs p w', w'.recs p)) := by
  cases hr : w.recs p with
  | none => simp [step, setFlags, hr]
  | some r =>
    cases hp : w.pfl p with
    | none => simp [step, setFlags, hr, hp, upd]
    | some pf =>
      simp only [step, setFlags, hr, hp, upd_same, Option.map_some]
      by_cases g : r.recovered = false ∧ supply (w.tok r.mint) = 0 ∧ pf.closed = false
      · rw [ite_eq_left ⟨g.1, g.2.1, g.2.2, Or.inl rfl⟩, ite_eq_left ⟨g.1, g.2.1, g.2.2, Or.inl rfl⟩]
        simp [exitObs, reconciled, hp]
      · rw [ite_eq_right (fun h' => g ⟨h'.1, h'.2.1, h'.2.2.1⟩),
            ite_eq_right (fun h' => g ⟨h'.1, h'.2.1, h'.2.2.1⟩)]

/-- **D2 (claim)** The relayed claim reads only the `resolved` receipt (its own precondition),
    never the lock / stale / closing flags. -/
theorem claim_gate_independent {p a s : Key} (f : Flags)
    (hres : ∀ pf, w.pfl p = some pf → f.resolved = pf.flags.resolved) :
    (step c .hookFree w (.claim p a s)).map (exitObs p) =
      (step c .hookFree (setFlags w p f) (.claim p a s)).map (exitObs p) := by
  cases hr : w.recs p with
  | none => simp [step, setFlags, hr]
  | some r =>
    cases hp : w.pfl p with
    | none => simp [step, setFlags, hr, hp, upd]
    | some pf =>
      have hf := hres pf hp
      have hh : auth (setFlags w p f) r a s ↔ auth w r a s := Iff.rfl
      simp only [step, setFlags, hr, hp, upd_same, Option.map_some]
      by_cases g : s ≠ c.E ∧ pf.owner = c.E ∧ pf.closed = false ∧ auth w r a s ∧
          pf.flags.resolved = true ∧ pf.receipt ≤ w.b.R
      · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
        rw [ite_eq_left ⟨g1, g2, g3, g4, g5, g6, Or.inl rfl⟩,
            ite_eq_left ⟨g1, g2, g3, hh.2 g4, hf.trans g5, g6, Or.inl rfl⟩]
        simp [exitObs]
      · rw [ite_eq_right (fun h' => g ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1,
              h'.2.2.2.2.2.1⟩),
            ite_eq_right (fun h' => g ⟨h'.1, h'.2.1, h'.2.2.1, hh.1 h'.2.2.2.1,
              hf.symm.trans h'.2.2.2.2.1, h'.2.2.2.2.2.1⟩)]

end Liveness

section Brick
variable {c : Ctx} {w w' : W}

/-- **R5 (one-line reason for D3)** With the verbatim transfer gate in the exit path, claim is
    unsatisfiable by construction: it needs the resolved receipt, which the gate refuses. -/
theorem claim_never_hookInPath (p a s : Key) : step c .hookInPath w (.claim p a s) = none := by
  cases h : step c .hookInPath w (.claim p a s) with
  | none => rfl
  | some w' =>
    obtain ⟨_, pf, _, _, ⟨_, _, _, _, hres, _, hmd⟩, _⟩ := claim_spec h
    rw [modeOk_hookInPath_iff, gate_false_of_resolved hres] at hmd; cases hmd

/-- One step of any kind, in the verbatim-gate-in-exit variant, keeps a resolved portfolio
    resolved and never lowers its capital. -/
theorem brick_step {op : Op} {p : Key} {pf : Pfl} (hp : w.pfl p = some pf)
    (hres : pf.flags.resolved = true) (h : step c .hookInPath w op = some w') :
    ∃ pf', w'.pfl p = some pf' ∧ pf'.flags.resolved = true ∧ pf.capital ≤ pf'.capital := by
  have hgate : gate pf.flags = false := gate_false_of_resolved hres
  have keep : w'.pfl = w.pfl → ∃ pf', w'.pfl p = some pf' ∧ pf'.flags.resolved = true ∧
      pf.capital ≤ pf'.capital := fun e => ⟨pf, by rw [e, hp], hres, Nat.le_refl _⟩
  have other : ∀ q v, w'.pfl = upd w.pfl q (some v) → p ≠ q → ∃ pf', w'.pfl p = some pf' ∧
      pf'.flags.resolved = true ∧ pf.capital ≤ pf'.capital :=
    fun q v e hne => ⟨pf, by rw [e, upd_ne _ _ hne, hp], hres, Nat.le_refl _⟩
  cases op with
  | mint q m a s =>
    obtain ⟨⟨_, _, hq, _⟩, rfl⟩ := mint_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
    · exact other q _ rfl e
  | openAcct m a o im => obtain ⟨_, rfl⟩ := openAcct_spec h; exact keep rfl
  | transfer q m src dst => exact keep (transfer_core_frame h).2
  | setOwner m a o s => obtain ⟨_, rfl⟩ := setOwner_spec h; exact keep rfl
  | plainTransfer m src dst => obtain ⟨_, rfl⟩ := plainTransfer_spec h; exact keep rfl
  | spoofExec q m => exact keep (by rw [spoofExec_spec h])
  | directBurn m a s => obtain ⟨_, rfl⟩ := directBurn_spec h; exact keep rfl
  | burn q a s =>
    obtain ⟨_, pf1, _, hq, ⟨_, _, _, _, _, hr1, _⟩, rfl⟩ := burn_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq; rw [hres] at hr1; cases hr1
    · exact other q _ rfl e
  | reconcile q => obtain ⟨_, _, _, _, _, rfl⟩ := reconcile_spec h; exact keep rfl
  | relayWithdraw q a s amt =>
    obtain ⟨_, pf1, _, hq, ⟨_, _, _, _, _, hmd⟩, rfl⟩ := relayWithdraw_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      rw [modeOk_hookInPath_iff, hgate] at hmd; cases hmd
    · exact other q _ rfl e
  | claim q a s => rw [claim_never_hookInPath] at h; cases h
  | coreClaim q =>
    obtain ⟨pf1, hq, ⟨_, _, _, hmd⟩, rfl⟩ := coreClaim_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      rw [modeOk_hookInPath_iff, hgate] at hmd; cases hmd
    · exact other q _ rfl e
  | sweep dust toI orphan => obtain ⟨_, rfl⟩ := sweep_spec h; exact keep rfl
  | deposit q amt =>
    obtain ⟨pf1, hq, _, rfl⟩ := deposit_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      exact ⟨_, upd_same _ _ _, hres, Nat.le_add_right _ _⟩
    · exact other q _ rfl e
  | crank q =>
    obtain ⟨pf1, hq, _, rfl⟩ := crank_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      exact ⟨_, upd_same _ _ _, hres, Nat.le_refl _⟩
    · exact other q _ rfl e
  | coreEvent q f rc fl =>
    obtain ⟨pf1, hq, _, rfl⟩ := coreEvent_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      exact ⟨_, upd_same _ _ _, by simp [hres], Nat.le_refl _⟩
    · exact other q _ rfl e
  | donate d => exact keep (by rw [donate_spec h])
  | advMint m a s => obtain ⟨_, rfl⟩ := advMint_spec h; exact keep rfl
  | advMintTo m a => obtain ⟨_, _, _, rfl⟩ := advMintTo_spec h; exact keep rfl

/-- **D3** The verbatim transfer gate placed in the exit path (including claim) is a permanent
    brick: once a resolved-payout receipt is present, NO sequence of ops (by anyone, including
    adversarial core events and keeper cranks) ever clears it or lowers the portfolio's capital.
    (Holds by construction — see `claim_never_hookInPath`; it covers this ONE variant only.) -/
theorem hookInPath_bricks_forever {ops : List Op} {p : Key} {pf : Pfl}
    (hp : w.pfl p = some pf) (hres : pf.flags.resolved = true)
    (h : run c .hookInPath w ops = some w') :
    ∃ pf', w'.pfl p = some pf' ∧ pf'.flags.resolved = true ∧ pf.capital ≤ pf'.capital := by
  induction ops generalizing w pf with
  | nil => simp only [run] at h; cases h; exact ⟨pf, hp, hres, Nat.le_refl _⟩
  | cons op ops ih =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i w1 h1
      obtain ⟨pf1, hp1, hres1, hle1⟩ := brick_step hp hres h1
      obtain ⟨pf2, hp2, hres2, hle2⟩ := ih hp1 hres1 h
      exact ⟨pf2, hp2, hres2, Nat.le_trans hle1 hle2⟩

end Brick

/-! ===========================================================================
    PART E — portfolio persistence, closed portfolios frozen, record lifecycle
    =========================================================================== -/

section Uniqueness
variable {c : Ctx} {md : Mode} {w w' : W}

/-- A portfolio, once created, is never removed (Lean `CloseAccount` stamps `MAGIC_CLOSED`;
    `InitPortfolio` needs a fresh account). -/
theorem step_pfl_persist {op : Op} {p : Key} (hp : w.pfl p ≠ none)
    (h : step c md w op = some w') : w'.pfl p ≠ none := by
  rcases step_pfl_shape h with e | ⟨q, v, e, _⟩
  · rw [e]; exact hp
  · rw [e]
    by_cases hq : p = q
    · subst hq; simp
    · rw [upd_ne _ _ hq]; exact hp

theorem run_pfl_persist {ops : List Op} {p : Key} (hp : w.pfl p ≠ none)
    (h : run c md w ops = some w') : w'.pfl p ≠ none := by
  induction ops generalizing w with
  | nil => simp only [run] at h; cases h; exact hp
  | cons op ops ih =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i w1 h1
      exact ih (step_pfl_persist hp h1) h

/-- A CLOSED portfolio is frozen: no step changes it (deposits, events and relays are refused). -/
theorem closed_frozen {op : Op} {p : Key} {pf : Pfl} (hp : w.pfl p = some pf)
    (hcl : pf.closed = true) (h : step c md w op = some w') : w'.pfl p = some pf := by
  rcases step_pfl_shape h with e | ⟨q, v, e, hq⟩
  · rw [e]; exact hp
  · rw [e]
    by_cases hpq : p = q
    · subst hpq
      rcases hq with hn | ⟨pf0, hp0, hc0, _⟩
      · rw [hp] at hn; cases hn
      · rw [hp] at hp0; cases hp0; rw [hcl] at hc0; cases hc0
    · rw [upd_ne _ _ hpq]; exact hp

theorem run_closed_frozen {ops : List Op} {p : Key} {pf : Pfl} (hp : w.pfl p = some pf)
    (hcl : pf.closed = true) (h : run c md w ops = some w') : w'.pfl p = some pf := by
  induction ops generalizing w with
  | nil => simp only [run] at h; cases h; exact hp
  | cons op ops ih =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i w1 h1
      exact ih (closed_frozen hp hcl h1) h

/-- **E2** A portfolio address is bound to an NFT at most once, ever: after any run, minting a
    second NFT on a portfolio that already existed always reverts. -/
theorem portfolio_bound_at_most_once {ops : List Op} {p : Key} (hp : w.pfl p ≠ none)
    (h : run c md w ops = some w') (m a s : Key) : step c md w' (.mint p m a s) = none := by
  cases hs : step c md w' (.mint p m a s) with
  | none => rfl
  | some w'' =>
    obtain ⟨⟨_, _, hnone, _⟩, _⟩ := mint_spec hs
    exact absurd hnone (run_pfl_persist hp h)

/-- A cleared record on an existing portfolio is never re-created. -/
theorem step_recs_none {op : Op} {p : Key} (hr : w.recs p = none) (hp : w.pfl p ≠ none)
    (h : step c md w op = some w') : w'.recs p = none := by
  rcases step_recs_shape h with e | ⟨q, v, e, hq⟩
  · rw [e]; exact hr
  · rw [e]
    by_cases hpq : p = q
    · subst hpq
      rcases hq with hn | ⟨r, hr', _⟩
      · exact absurd hn hp
      · rw [hr] at hr'; cases hr'
    · rw [upd_ne _ _ hpq]; exact hr

theorem run_recs_none {ops : List Op} {p : Key} (hr : w.recs p = none) (hp : w.pfl p ≠ none)
    (h : run c md w ops = some w') : w'.recs p = none := by
  induction ops generalizing w with
  | nil => simp only [run] at h; cases h; exact hr
  | cons op ops ih =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i w1 h1
      exact ih (step_recs_none hr hp h1) (step_pfl_persist hp h1) h

/-- A recovered record is never rewritten: it stays, or it is cleared (by burn). -/
theorem step_recs_recovered {op : Op} {p : Key} {r : Rec} (hr : w.recs p = some r)
    (hrec : r.recovered = true) (hp : w.pfl p ≠ none) (h : step c md w op = some w') :
    w'.recs p = some r ∨ w'.recs p = none := by
  rcases step_recs_shape h with e | ⟨q, v, e, hq⟩
  · rw [e]; exact Or.inl hr
  · rw [e]
    by_cases hpq : p = q
    · subst hpq
      rcases hq with hn | ⟨r', hr', hv⟩
      · exact absurd hn hp
      · rw [hr] at hr'; cases hr'
        rcases hv with hv | hv
        · subst hv; exact Or.inr (upd_same _ _ _)
        · rw [hrec] at hv; cases hv
    · rw [upd_ne _ _ hpq]; exact Or.inl hr

theorem run_recs_recovered {ops : List Op} {p : Key} {r : Rec} (hr : w.recs p = some r)
    (hrec : r.recovered = true) (hp : w.pfl p ≠ none) (h : run c md w ops = some w') :
    w'.recs p = some r ∨ w'.recs p = none := by
  induction ops generalizing w with
  | nil => simp only [run] at h; cases h; exact Or.inl hr
  | cons op ops ih =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i w1 h1
      have hp1 := step_pfl_persist hp h1
      rcases step_recs_recovered hr hrec hp h1 with h1r | h1n
      · exact ih h1r hp1 h
      · exact Or.inr (run_recs_none h1n hp1 h)

/-- Nobody can act on a portfolio without a record. -/
theorem not_canAct_of_none {p s : Key} (hr : w.recs p = none) : ¬ canAct c w p s := by
  rintro ⟨_, r, _, _, hr', _⟩; rw [hr] at hr'; cases hr'

/-- On a recovered record only `lastHolder` can act, whatever tokens exist. -/
theorem canAct_recovered_only {p s : Key} {r : Rec} (hr : w.recs p = some r)
    (hrec : r.recovered = true) (h : canAct c w p s) : s = r.lastHolder := by
  obtain ⟨_, r', _, _, hr', _, _, hauth⟩ := h
  rw [hr] at hr'; cases hr'
  rcases hauth with ⟨_, e⟩ | ⟨hf, _⟩
  · exact e
  · rw [hrec] at hf; cases hf

/-- **E4** After Burn nobody can act on the portfolio, at that point and after ANY later run
    (a look-alike mint re-created at the burned address authorizes nothing). -/
theorem burned_authorizes_nothing {p a s : Key} {ops : List Op} {w'' : W}
    (h : step c md w (.burn p a s) = some w') (hrun : run c md w' ops = some w'') :
    ∀ s', ¬ canAct c w' p s' ∧ ¬ canAct c w'' p s' := by
  obtain ⟨_, pf, _, hp, _, rfl⟩ := burn_spec h
  have hn : (upd w.recs p none) p = none := upd_same _ _ _
  have hpp : (upd w.pfl p (some { pf with closed := true })) p ≠ none := by simp
  intro s'
  exact ⟨not_canAct_of_none hn, not_canAct_of_none (run_recs_none hn hpp hrun)⟩

/-- **E4 (reconcile)** After Reconcile only the recorded `lastHolder` can ever act on the
    portfolio, at that point and after ANY later run — in particular no holder of a look-alike
    mint re-created at the closed mint address. -/
theorem reconciled_only_lastHolder {p : Key} {r : Rec} {ops : List Op} {w'' : W}
    (hr : w.recs p = some r) (h : step c md w (.reconcile p) = some w')
    (hrun : run c md w' ops = some w'') :
    ∀ s', (canAct c w' p s' → s' = r.lastHolder) ∧ (canAct c w'' p s' → s' = r.lastHolder) := by
  obtain ⟨r0, pf, hr0, hp, _, rfl⟩ := reconcile_spec h
  rw [hr] at hr0; cases hr0
  have hr' : (reconciled w p r).recs p = some { r with recovered := true } := upd_same _ _ _
  have hpp : (reconciled w p r).pfl p ≠ none := by simp [reconciled, hp]
  intro s'
  refine ⟨fun hc => by
    have := canAct_recovered_only (r := { r with recovered := true }) hr' rfl hc; exact this,
    fun hc => ?_⟩
  rcases run_recs_recovered (r := { r with recovered := true }) hr' rfl hpp hrun with h1 | h1
  · have := canAct_recovered_only (r := { r with recovered := true }) h1 rfl hc; exact this
  · exact absurd hc (not_canAct_of_none h1)

end Uniqueness

/-! ===========================================================================
    PART B7 — the ownership invariant `Bound` and its preservation
    =========================================================================== -/

/-- The token ledger of a bound mint is well-formed, the recorded `lastHolder` holds the unit
    whenever it exists, and every account holding a unit has an immutable owner (M12). -/
def TokOk (t : Tok) (lh : Key) : Prop :=
  t.accts.Nodup ∧ supply t ≤ 1 ∧
  (supply t = 1 → ∃ a, a ∈ t.accts ∧ t.owner a = lh ∧ t.init a = true ∧ t.bal a = 1) ∧
  (∀ a, a ∈ t.accts → 1 ≤ t.bal a → t.immut a = true)

/-- A live record: its portfolio exists, is escrowed (owner `E`) and OPEN; its `lastHolder` is a
    real key; and while not recovered, its mint is pinned, its ledger is `TokOk`, and no other
    non-recovered record shares the mint. -/
def RecOk (c : Ctx) (w : W) (p : Key) (r : Rec) : Prop :=
  (∃ pf, w.pfl p = some pf ∧ pf.owner = c.E ∧ pf.closed = false) ∧
  (r.lastHolder ≠ c.E ∧ r.lastHolder ≠ 0) ∧
  (r.recovered = false →
    w.cfg r.mint = some (pinned c) ∧ TokOk (w.tok r.mint) r.lastHolder ∧
    ∀ p2 r2, w.recs p2 = some r2 → r2.recovered = false → r2.mint = r.mint → p2 = p)

/-- An escrowed portfolio WITHOUT a record (after a satellite burn) is closed, empty, FLAT (no
    legs / locked margin — compiled CloseAccount's precondition, Gemini P0-1) and has no pending
    receipt. -/
def Orphan (c : Ctx) (w : W) : Prop :=
  ∀ p pf, w.pfl p = some pf → pf.owner = c.E → w.recs p = none →
    pf.closed = true ∧ pf.capital = 0 ∧ pf.flags.resolved = false ∧ pf.flat = true

/-- **Bound** (the M5 invariant). -/
def Bound (c : Ctx) (w : W) : Prop := (∀ p r, w.recs p = some r → RecOk c w p r) ∧ Orphan c w

theorem TokOk_openTok {t : Tok} {lh a o : Key} {im : Bool} (ha : a ∉ t.accts) (h : TokOk t lh) :
    TokOk (openTok t a o im) lh := by
  obtain ⟨hnd, hs, hh, himm⟩ := h
  have hsup : supply (openTok t a o im) = supply t := by
    simp only [supply, openTok, List.map_cons, List.sum_cons, upd_same,
      sum_map_upd_notin _ _ _ ha, Nat.zero_add]
  refine ⟨List.nodup_cons.mpr ⟨ha, hnd⟩, hsup ▸ hs, fun h1 => ?_, fun x hx hb => ?_⟩
  · obtain ⟨a', ha', ho, hi, hb⟩ := hh (hsup ▸ h1)
    have hne : a' ≠ a := fun e => ha (e ▸ ha')
    refine ⟨a', List.mem_cons_of_mem _ ha', ?_, ?_, ?_⟩
    · simp only [openTok, upd_ne _ _ hne, ho]
    · simp only [openTok, upd_ne _ _ hne, hi]
    · simp only [openTok, upd_ne _ _ hne, hb]
  · by_cases e : x = a
    · subst e; simp [openTok] at hb
    · simp only [openTok, upd_ne _ _ e] at hb ⊢
      rcases List.mem_cons.mp hx with h' | h'
      · exact absurd h' e
      · exact himm x h' hb

theorem TokOk_burnOne {t : Tok} {lh a : Key} (ha : a ∈ t.accts) (hb : 1 ≤ t.bal a)
    (h : TokOk t lh) : TokOk { t with bal := upd t.bal a (t.bal a - 1) } lh := by
  obtain ⟨hnd, hs, _, _⟩ := h
  have hm := sum_map_upd_mem t.accts t.bal (t.bal a - 1) hnd ha
  have hle := le_sum_of_mem t.accts t.bal ha
  unfold supply at hs
  have h0 : supply { t with bal := upd t.bal a (t.bal a - 1) } = 0 := by
    unfold supply; dsimp only; omega
  refine ⟨hnd, by omega, fun h1 => by omega, fun x hx hbx => ?_⟩
  have := le_sum_of_mem t.accts (upd t.bal a (t.bal a - 1)) hx
  unfold supply at h0; dsimp only at h0 hbx; omega

theorem TokOk_setOwner {t : Tok} {lh a o : Key} (hi : t.immut a = false) (h : TokOk t lh) :
    TokOk { t with owner := upd t.owner a o } lh := by
  obtain ⟨hnd, hs, hh, himm⟩ := h
  refine ⟨hnd, hs, fun h1 => ?_, himm⟩
  obtain ⟨a', ha', ho, hin, hb⟩ := hh h1
  have hne : a' ≠ a := by
    intro e; subst e; rw [himm a' ha' (by omega)] at hi; cases hi
  exact ⟨a', ha', by simp only [upd_ne _ _ hne, ho], hin, hb⟩

theorem TokOk_transfer {t : Tok} {lh src dst : Key} (h : TokOk t lh)
    (hsrc : src ∈ t.accts) (hdst : dst ∈ t.accts) (hne : src ≠ dst) (hb : t.bal src = 1)
    (hid : t.init dst = true) (himd : t.immut dst = true) :
    TokOk { t with bal := upd (upd t.bal src 0) dst (t.bal dst + 1) } (t.owner dst) := by
  obtain ⟨hnd, hs, _, himm⟩ := h
  have h2 := two_le_sum t.accts t.bal hnd hsrc hdst hne
  have hsum := sum_upd2 t.accts t.bal 0 (t.bal dst + 1) hnd hsrc hdst hne
  unfold supply at hs
  refine ⟨hnd, by unfold supply; dsimp only; omega,
    fun _ => ⟨dst, hdst, rfl, hid, ?_⟩, fun x hx hbx => ?_⟩
  · dsimp only; rw [upd_same]; omega
  · dsimp only at hbx ⊢
    by_cases ed : x = dst
    · subst ed; exact himd
    · rw [upd_ne _ _ ed] at hbx
      by_cases es : x = src
      · subst es; rw [upd_same] at hbx; omega
      · rw [upd_ne _ _ es] at hbx; exact himm x hx hbx

/-- How a step changes the portfolio map, for the `Bound` frame: every portfolio keeps its
    existence, owner and closed stamp, and only an un-escrowed one or one WITH a record may
    otherwise change. -/
def PflFrame (c : Ctx) (w w' : W) : Prop :=
  ∀ p, (w.pfl p = none ∧ w'.pfl p = none) ∨
    ∃ pf pf', w.pfl p = some pf ∧ w'.pfl p = some pf' ∧ pf'.owner = pf.owner ∧
      pf'.closed = pf.closed ∧ (pf' = pf ∨ pf.owner ≠ c.E ∨ w.recs p ≠ none)

theorem pflFrame_of_eq {c : Ctx} {w w' : W} (h : w'.pfl = w.pfl) : PflFrame c w w' := by
  intro p
  cases hp : w.pfl p with
  | none => exact Or.inl ⟨rfl, by rw [h, hp]⟩
  | some pf => exact Or.inr ⟨pf, pf, rfl, by rw [h, hp], rfl, rfl, Or.inl rfl⟩

theorem pflFrame_upd {c : Ctx} {w w' : W} {q : Key} {pf0 v : Pfl} (hq : w.pfl q = some pf0)
    (h : w'.pfl = upd w.pfl q (some v)) (ho : v.owner = pf0.owner) (hc : v.closed = pf0.closed)
    (hx : v = pf0 ∨ pf0.owner ≠ c.E ∨ w.recs q ≠ none) : PflFrame c w w' := by
  intro p
  by_cases e : p = q
  · subst e; exact Or.inr ⟨pf0, v, hq, by rw [h, upd_same], ho, hc, hx⟩
  · have hp' : w'.pfl p = w.pfl p := by rw [h, upd_ne _ _ e]
    cases hp : w.pfl p with
    | none => exact Or.inl ⟨rfl, by rw [hp', hp]⟩
    | some pf => exact Or.inr ⟨pf, pf, rfl, by rw [hp', hp], rfl, rfl, Or.inl rfl⟩

/-- Frame lemma: `Bound` survives any step that keeps the records, keeps live mints' configs,
    keeps every live ledger `TokOk`, and is a `PflFrame`. -/
theorem bound_frame {c : Ctx} {w w' : W} (hB : Bound c w) (hrecs : w'.recs = w.recs)
    (hcfg : ∀ p r, w.recs p = some r → r.recovered = false → w'.cfg r.mint = w.cfg r.mint)
    (htok : ∀ p r, w.recs p = some r → r.recovered = false →
      TokOk (w.tok r.mint) r.lastHolder → TokOk (w'.tok r.mint) r.lastHolder)
    (hpfl : PflFrame c w w') : Bound c w' := by
  refine ⟨fun p r hr => ?_, fun p pf' hp' ho hn => ?_⟩
  · rw [hrecs] at hr
    obtain ⟨⟨pf, hp, ho, hcl⟩, hl, hlive⟩ := hB.1 p r hr
    refine ⟨?_, hl, fun hrec => ?_⟩
    · rcases hpfl p with ⟨hn, _⟩ | ⟨pf1, pf', hp1, hp', ho', hc', _⟩
      · rw [hp] at hn; cases hn
      · rw [hp] at hp1; cases hp1
        exact ⟨pf', hp', ho'.trans ho, hc'.trans hcl⟩
    · obtain ⟨hc, ht, hinj⟩ := hlive hrec
      exact ⟨(hcfg p r hr hrec).trans hc, htok p r hr hrec ht,
        fun p2 r2 h2 => hinj p2 r2 (by rw [← hrecs]; exact h2)⟩
  · rw [hrecs] at hn
    rcases hpfl p with ⟨_, hn'⟩ | ⟨pf, pf1, hp, hp1, ho', hc', hx⟩
    · rw [hp'] at hn'; cases hn'
    · rw [hp'] at hp1; cases hp1
      rcases hx with e | hne | hne
      · subst e; exact hB.2 p _ hp ho hn
      · exact absurd (ho'.symm.trans ho) hne
      · exact absurd hn hne

/-- A mint whose config is not `pinned` is not the mint of any live non-recovered record. -/
theorem not_bound_mint {c : Ctx} {w : W} (hB : Bound c w) {m : Key}
    (hm : w.cfg m ≠ some (pinned c)) :
    ∀ p r, w.recs p = some r → r.recovered = false → r.mint ≠ m := by
  intro p r hr hrec e
  exact hm (e ▸ ((hB.1 p r hr).2.2 hrec).1)

/-- An open escrowed portfolio has a record (so an un-recorded escrowed portfolio is closed). -/
theorem open_escrowed_has_rec {c : Ctx} {w : W} (hB : Bound c w) {q : Key} {pf : Pfl}
    (hq : w.pfl q = some pf) (hcl : pf.closed = false) : pf.owner ≠ c.E ∨ w.recs q ≠ none := by
  by_cases ho : pf.owner = c.E
  · by_cases hr : w.recs q = none
    · rw [(hB.2 q pf hq ho hr).1] at hcl; cases hcl
    · exact Or.inr hr
  · exact Or.inl ho

section BoundPres
variable {c : Ctx} {md : Mode} {w w' : W}

theorem keep_cfg (h : w'.cfg = w.cfg) :
    ∀ p r, w.recs p = some r → r.recovered = false → w'.cfg r.mint = w.cfg r.mint :=
  fun _ _ _ _ => by rw [h]

theorem keep_tok (h : w'.tok = w.tok) : ∀ p r, w.recs p = some r → r.recovered = false →
    TokOk (w.tok r.mint) r.lastHolder → TokOk (w'.tok r.mint) r.lastHolder :=
  fun _ _ _ _ ht => by rw [h]; exact ht

/-- Token update at a mint that is not bound keeps every live ledger. -/
theorem keep_tok_unbound (hB : Bound c w) {m : Key} {t : Tok} (hm : w.cfg m ≠ some (pinned c)) :
    ∀ p r, w.recs p = some r → r.recovered = false → TokOk (w.tok r.mint) r.lastHolder →
      TokOk (upd w.tok m t r.mint) r.lastHolder := by
  intro p r hr hrec ht
  rw [upd_ne _ _ (not_bound_mint hB hm p r hr hrec)]; exact ht

/-- Updating config at a mint that is not bound keeps live configs. -/
theorem keep_cfg_unbound (hB : Bound c w) {m : Key} {v : Option Cfg}
    (hm : w.cfg m ≠ some (pinned c)) :
    ∀ p r, w.recs p = some r → r.recovered = false → upd w.cfg m v r.mint = w.cfg r.mint := by
  intro p r hr hrec
  rw [upd_ne _ _ (not_bound_mint hB hm p r hr hrec)]

/-- Token update at mint `m` that is `TokOk`-preserving for every ledger state. -/
theorem keep_tok_at {m : Key} {f : Tok → Tok} (hf : ∀ lh, TokOk (w.tok m) lh → TokOk (f (w.tok m)) lh) :
    ∀ p r, w.recs p = some r → r.recovered = false → TokOk (w.tok r.mint) r.lastHolder →
      TokOk (upd w.tok m (f (w.tok m)) r.mint) r.lastHolder := by
  intro p r _ _ ht
  by_cases e : r.mint = m
  · rw [e, upd_same]; rw [e] at ht; exact hf _ ht
  · rw [upd_ne _ _ e]; exact ht

/-- **B7** `Bound` is preserved by every step (both modes). -/
theorem bound_preserved {op : Op} (hB : Bound c w) (h : step c md w op = some w') :
    Bound c w' := by
  cases op with
  | mint p m a s =>
    obtain ⟨⟨hsE, hs0, hpn, hrn, hcn⟩, rfl⟩ := mint_spec h
    have hmb := not_bound_mint hB (m := m) (by rw [hcn]; simp)
    refine ⟨fun q r hr => ?_, fun q pf hq ho hn => ?_⟩
    · dsimp only at hr ⊢
      by_cases e : q = p
      · subst e
        simp only [upd_same, Option.some.injEq] at hr
        subst hr
        refine ⟨⟨_, upd_same _ _ _, rfl, rfl⟩, ⟨hsE, hs0⟩, fun _ => ⟨upd_same _ _ _, ?_, ?_⟩⟩
        · simp only [upd_same]
          refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_, fun _ => ?_,
            fun _ _ _ => rfl⟩
          · simp [supply, mintTok]
          · exact ⟨a, by simp [mintTok], rfl, rfl, by simp [mintTok]⟩
        · intro p2 r2 h2 hrec2 hm2
          dsimp only at h2
          by_cases e2 : p2 = q
          · exact e2
          · rw [upd_ne _ _ e2] at h2
            exact absurd hm2 (hmb p2 r2 h2 hrec2)
      · rw [upd_ne _ _ e] at hr
        obtain ⟨⟨pf, hp, ho, hcl⟩, hl, hlive⟩ := hB.1 q r hr
        refine ⟨⟨pf, by dsimp only; rw [upd_ne _ _ e]; exact hp, ho, hcl⟩, hl, fun hrec => ?_⟩
        obtain ⟨hc, ht, hinj⟩ := hlive hrec
        have hrm := hmb q r hr hrec
        refine ⟨by dsimp only; rw [upd_ne _ _ hrm]; exact hc, by dsimp only; rw [upd_ne _ _ hrm]; exact ht, ?_⟩
        intro p2 r2 h2 hrec2 hm2
        dsimp only at h2
        by_cases e2 : p2 = p
        · subst e2; simp only [upd_same, Option.some.injEq] at h2; subst h2
          exact absurd hm2.symm hrm
        · rw [upd_ne _ _ e2] at h2; exact hinj p2 r2 h2 hrec2 hm2
    · dsimp only at hq hn
      by_cases e : q = p
      · subst e; simp at hn
      · rw [upd_ne _ _ e] at hq hn; exact hB.2 q pf hq ho hn
  | openAcct m a o im =>
    obtain ⟨⟨_, ha⟩, rfl⟩ := openAcct_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok_at (f := fun t => openTok t a o im) (fun _ ht => TokOk_openTok ha ht))
      (pflFrame_of_eq rfl)
  | transfer p m src dst =>
    obtain ⟨r0, pf0, hr0, hp0, ⟨_, hm0, hrec0, _, hsrc, hdst, hne, _, hid, hb, _, hd0, hdE, himd⟩,
      rfl⟩ := transfer_spec h
    obtain ⟨⟨pf, hp, ho, hcl⟩, _, hlive0⟩ := hB.1 p r0 hr0
    obtain ⟨hc0, ht0, hinj0⟩ := hlive0 hrec0
    rw [hm0] at ht0
    refine ⟨fun q r hr => ?_, fun q pf' hq ho' hn => ?_⟩
    · dsimp only at hr ⊢
      by_cases e : q = p
      · subst e
        simp only [upd_same, Option.some.injEq] at hr
        subst hr
        refine ⟨⟨pf, hp, ho, hcl⟩, ⟨hdE, hd0⟩, fun _ => ⟨hc0, ?_, ?_⟩⟩
        · dsimp only; rw [hm0, upd_same]; exact TokOk_transfer ht0 hsrc hdst hne hb hid himd
        · intro p2 r2 h2 hrec2 hm2
          dsimp only at h2
          by_cases e2 : p2 = q
          · exact e2
          · rw [upd_ne _ _ e2] at h2; exact hinj0 p2 r2 h2 hrec2 hm2
      · rw [upd_ne _ _ e] at hr
        obtain ⟨hpf, hl, hlive⟩ := hB.1 q r hr
        refine ⟨hpf, hl, fun hrec => ?_⟩
        obtain ⟨hc, ht, hinj⟩ := hlive hrec
        have hrm : r.mint ≠ m := fun em => e (hinj0 q r hr hrec (em.trans hm0.symm))
        refine ⟨hc, by dsimp only; rw [upd_ne _ _ hrm]; exact ht, ?_⟩
        intro p2 r2 h2 hrec2 hm2
        dsimp only at h2
        by_cases e2 : p2 = p
        · subst e2; simp only [upd_same, Option.some.injEq] at h2; subst h2
          exact absurd (hm2.symm.trans hm0) hrm
        · rw [upd_ne _ _ e2] at h2; exact hinj p2 r2 h2 hrec2 hm2
    · dsimp only at hq hn
      by_cases e : q = p
      · subst e; simp at hn
      · rw [upd_ne _ _ e] at hn; exact hB.2 q pf' hq ho' hn
  | setOwner m a o s =>
    obtain ⟨⟨_, _, _, hi⟩, rfl⟩ := setOwner_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok_at (f := fun t => { t with owner := upd t.owner a o }) (fun _ ht => TokOk_setOwner hi ht))
      (pflFrame_of_eq rfl)
  | plainTransfer m src dst =>
    obtain ⟨⟨_, hpin, _⟩, rfl⟩ := plainTransfer_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok_unbound hB hpin) (pflFrame_of_eq rfl)
  | spoofExec p m => rw [spoofExec_spec h]; exact hB
  | directBurn m a s =>
    obtain ⟨⟨ha, _, _, hb1⟩, rfl⟩ := directBurn_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok_at (f := fun t => { t with bal := upd t.bal a (t.bal a - 1) }) (fun _ ht => TokOk_burnOne ha hb1 ht))
      (pflFrame_of_eq rfl)
  | burn p a s =>
    obtain ⟨r0, pf0, hr0, hp0, ⟨_, ho0, _, _, hcap, hres, hflat, _⟩, rfl⟩ := burn_spec h
    have hlive0 := (hB.1 p r0 hr0).2.2
    have hat : ∀ q r, w.recs q = some r → q ≠ p → r.recovered = false →
        burnTok w r0 r.mint = w.tok r.mint ∧ burnCfg w r0 r.mint = w.cfg r.mint := by
      intro q r hr e hrec
      apply burnTok_at
      cases hr0r : r0.recovered
      · exact Or.inr (fun em => e ((hlive0 hr0r).2.2 q r hr hrec em.symm))
      · exact Or.inl rfl
    refine ⟨fun q r hr => ?_, fun q pf' hq ho' hn => ?_⟩
    · dsimp only at hr ⊢
      by_cases e : q = p
      · subst e; simp at hr
      · rw [upd_ne _ _ e] at hr
        obtain ⟨⟨pf, hp, ho, hcl⟩, hl, hlive⟩ := hB.1 q r hr
        refine ⟨⟨pf, by dsimp only; rw [upd_ne _ _ e]; exact hp, ho, hcl⟩, hl, fun hrec => ?_⟩
        obtain ⟨hc, ht, hinj⟩ := hlive hrec
        obtain ⟨htk, hcf⟩ := hat q r hr e hrec
        refine ⟨by dsimp only; rw [hcf]; exact hc, by dsimp only; rw [htk]; exact ht, ?_⟩
        intro p2 r2 h2 hrec2 hm2
        dsimp only at h2
        by_cases e2 : p2 = p
        · subst e2; simp at h2
        · rw [upd_ne _ _ e2] at h2; exact hinj p2 r2 h2 hrec2 hm2
    · dsimp only at hq hn
      by_cases e : q = p
      · subst e; rw [upd_same] at hq; cases hq
        exact ⟨rfl, hcap, hres, hflat⟩
      · rw [upd_ne _ _ e] at hq hn; exact hB.2 q pf' hq ho' hn
  | reconcile p =>
    obtain ⟨r0, pf0, hr0, hp0, ⟨hrec0, _⟩, rfl⟩ := reconcile_spec h
    obtain ⟨hpf0, hl0, hlive0⟩ := hB.1 p r0 hr0
    have hinj0 := (hlive0 hrec0).2.2
    refine ⟨fun q r hr => ?_, fun q pf' hq ho' hn => ?_⟩
    · simp only [reconciled] at hr ⊢
      by_cases e : q = p
      · subst e
        simp only [upd_same, Option.some.injEq] at hr
        subst hr
        exact ⟨hpf0, hl0, fun h' => by simp at h'⟩
      · rw [upd_ne _ _ e] at hr
        obtain ⟨hpf, hl, hlive⟩ := hB.1 q r hr
        refine ⟨hpf, hl, fun hrec => ?_⟩
        obtain ⟨hc, ht, hinj⟩ := hlive hrec
        have hrm : r.mint ≠ r0.mint := fun em => e (hinj0 q r hr hrec em)
        refine ⟨by dsimp only; rw [upd_ne _ _ hrm]; exact hc, by dsimp only; rw [upd_ne _ _ hrm]; exact ht, ?_⟩
        intro p2 r2 h2 hrec2 hm2
        dsimp only at h2
        by_cases e2 : p2 = p
        · subst e2; simp only [upd_same, Option.some.injEq] at h2; subst h2
          simp at hrec2
        · rw [upd_ne _ _ e2] at h2; exact hinj p2 r2 h2 hrec2 hm2
    · simp only [reconciled] at hq hn
      by_cases e : q = p
      · subst e; simp at hn
      · rw [upd_ne _ _ e] at hn; exact hB.2 q pf' hq ho' hn
  | relayWithdraw p a s amt =>
    obtain ⟨_, pf0, hr0, hp0, _, rfl⟩ := relayWithdraw_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok rfl)
      (pflFrame_upd hp0 rfl rfl rfl (Or.inr (Or.inr (by rw [hr0]; simp))))
  | claim p a s =>
    obtain ⟨_, pf0, hr0, hp0, _, rfl⟩ := claim_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok rfl)
      (pflFrame_upd hp0 rfl rfl rfl (Or.inr (Or.inr (by rw [hr0]; simp))))
  | coreClaim p =>
    obtain ⟨pf0, hp0, ⟨hcl, _⟩, rfl⟩ := coreClaim_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok rfl)
      (pflFrame_upd hp0 rfl rfl rfl (Or.inr (open_escrowed_has_rec hB hp0 hcl)))
  | sweep dust toI orphan => obtain ⟨_, rfl⟩ := sweep_spec h; exact hB
  | deposit p amt =>
    obtain ⟨pf0, hp0, ⟨hcl, _⟩, rfl⟩ := deposit_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok rfl)
      (pflFrame_upd hp0 rfl rfl rfl (Or.inr (open_escrowed_has_rec hB hp0 hcl)))
  | crank p =>
    obtain ⟨pf0, hp0, hcl, rfl⟩ := crank_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok rfl)
      (pflFrame_upd hp0 rfl rfl rfl (Or.inr (open_escrowed_has_rec hB hp0 hcl)))
  | coreEvent p f rc fl =>
    obtain ⟨pf0, hp0, hcl, rfl⟩ := coreEvent_spec h
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok rfl)
      (pflFrame_upd hp0 rfl rfl rfl (Or.inr (open_escrowed_has_rec hB hp0 hcl)))
  | donate d => rw [donate_spec h]; exact hB
  | advMint m a s =>
    obtain ⟨⟨hcn, _⟩, rfl⟩ := advMint_spec h
    have hpin : w.cfg m ≠ some (pinned c) := by rw [hcn]; simp
    exact bound_frame hB rfl (keep_cfg_unbound hB hpin) (keep_tok_unbound hB hpin)
      (pflFrame_of_eq rfl)
  | advMintTo m a =>
    obtain ⟨cf, hcf, ⟨hma, _⟩, rfl⟩ := advMintTo_spec h
    have hpin : w.cfg m ≠ some (pinned c) := by
      rw [hcf]; intro e; cases e; exact hma rfl
    exact bound_frame hB rfl (keep_cfg rfl) (keep_tok_unbound hB hpin) (pflFrame_of_eq rfl)

/-- `Bound` along any run. -/
theorem run_bound {ops : List Op} (hB : Bound c w) (h : run c md w ops = some w') : Bound c w' := by
  induction ops generalizing w with
  | nil => simp only [run] at h; cases h; exact hB
  | cons op ops ih =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i w1 h1
      exact ih (bound_preserved hB h1) h

end BoundPres

/-! ===========================================================================
    PART B8 / D — ownership mirror, exit liveness, no stranding, nothing unreachable
    =========================================================================== -/

section Mirror
variable {c : Ctx} {md : Mode} {w : W}

/-- **B8** Ownership mirror: on a live (non-recovered) record, the parties that can act on the
    portfolio are exactly the (non-PDA) holders of the bound NFT, and there is at most one. -/
theorem ownership_mirror (hB : Bound c w) {p : Key} {r : Rec} (hr : w.recs p = some r)
    (hrec : r.recovered = false) :
    (∀ s, canAct c w p s ↔ (s ≠ c.E ∧ ∃ a, holds w r.mint a s)) ∧
    (∀ s1 s2, canAct c w p s1 → canAct c w p s2 → s1 = s2) := by
  obtain ⟨⟨pf, hp, ho, _⟩, _, hlive⟩ := hB.1 p r hr
  obtain ⟨_, ⟨hnd, hs, _, _⟩, _⟩ := hlive hrec
  have mir : ∀ s, canAct c w p s ↔ (s ≠ c.E ∧ ∃ a, holds w r.mint a s) := by
    intro s
    constructor
    · rintro ⟨hsE, r', pf', a, hr', _, _, hauth⟩
      rw [hr] at hr'; cases hr'
      rcases hauth with ⟨ht, _⟩ | ⟨_, hh⟩
      · rw [hrec] at ht; cases ht
      · exact ⟨hsE, a, hh⟩
    · rintro ⟨hsE, a, hh⟩
      exact ⟨hsE, r, pf, a, hr, hp, ho, Or.inr ⟨hrec, hh⟩⟩
  refine ⟨mir, fun s1 s2 h1 h2 => ?_⟩
  obtain ⟨_, a1, ha1, ho1, _, hb1⟩ := (mir s1).1 h1
  obtain ⟨_, a2, ha2, ho2, _, hb2⟩ := (mir s2).1 h2
  have := holder_unique (w.tok r.mint) hnd hs ha1 hb1 ha2 hb2
  subst this
  exact ho1.symm.trans ho2

/-- **B8' (recovered)** After reconcile, exactly `lastHolder` can act (no NFT involved). -/
theorem canAct_recovered (hB : Bound c w) {p : Key} {r : Rec} (hr : w.recs p = some r)
    (hrec : r.recovered = true) : ∀ s, canAct c w p s ↔ s = r.lastHolder := by
  obtain ⟨⟨pf, hp, ho, _⟩, hlE, _⟩ := hB.1 p r hr
  intro s
  refine ⟨canAct_recovered_only hr hrec, fun e => ?_⟩
  subst e
  exact ⟨hlE.1, r, pf, 0, hr, hp, ho, Or.inl ⟨hrec, rfl⟩⟩

/-- **D6** The recorded last holder holds the live NFT whenever it exists. -/
theorem lastHolder_is_holder (hB : Bound c w) {p : Key} {r : Rec} (hr : w.recs p = some r)
    (hrec : r.recovered = false) (h1 : supply (w.tok r.mint) = 1) :
    ∃ a, holds w r.mint a r.lastHolder := by
  obtain ⟨a, ha, ho, hi, hb⟩ := ((hB.1 p r hr).2.2 hrec).2.1.2.2.1 h1
  exact ⟨a, ha, ho, hi, hb⟩

/-- **D6' (M12)** Every account holding a live NFT has an immutable owner. -/
theorem holder_immutable (hB : Bound c w) {p a s : Key} {r : Rec} (hr : w.recs p = some r)
    (hrec : r.recovered = false) (hh : holds w r.mint a s) : (w.tok r.mint).immut a = true :=
  ((hB.1 p r hr).2.2 hrec).2.1.2.2.2 a hh.1 (Nat.le_of_eq hh.2.2.2.symm)

/-- **D6'' (M12 hardening, proved)** Token-2022 `SetAuthority(AccountOwner)` can never move
    control of a live NFT: after any successful owner change, the holders of every live NFT are
    exactly the same parties as before. (So D6 holds with `setOwner` in the op set.) -/
theorem setOwner_keeps_holder (hB : Bound c w) {p m a o s : Key} {r : Rec} {w' : W}
    (hr : w.recs p = some r) (hrec : r.recovered = false)
    (h : step c md w (.setOwner m a o s) = some w') :
    ∀ a' s', holds w' r.mint a' s' ↔ holds w r.mint a' s' := by
  obtain ⟨⟨_, _, _, hi⟩, rfl⟩ := setOwner_spec h
  intro a' s'
  by_cases em : r.mint = m
  · subst em
    unfold holds
    simp only [upd_same]
    by_cases ea : a' = a
    · subst ea
      have hnot : ¬ (a' ∈ (w.tok r.mint).accts ∧ (w.tok r.mint).bal a' = 1) := by
        rintro ⟨ha, hb⟩
        have := ((hB.1 p r hr).2.2 hrec).2.1.2.2.2 a' ha (Nat.le_of_eq hb.symm)
        rw [this] at hi; cases hi
      constructor
      · rintro ⟨ha, _, _, hb⟩; exact absurd ⟨ha, hb⟩ hnot
      · rintro ⟨ha, _, _, hb⟩; exact absurd ⟨ha, hb⟩ hnot
    · simp only [upd_ne _ _ ea]
  · unfold holds; simp only [upd_ne _ _ em]

/-- At most one party can act on a recorded portfolio (live NFT: B1; recovered: `lastHolder`). -/
theorem canAct_unique (hB : Bound c w) {p s1 s2 : Key} (h1 : canAct c w p s1)
    (h2 : canAct c w p s2) : s1 = s2 := by
  obtain ⟨r, _, _, hr, _⟩ := h1.2
  cases hrec : r.recovered
  · exact (ownership_mirror hB hr hrec).2 s1 s2 h1 h2
  · exact (canAct_recovered_only hr hrec h1).trans (canAct_recovered_only hr hrec h2).symm

/-- `s` can relay every owner-gated op on `p` in the hook-free design: Op 7 for every amount
    Thm 4a allows, the claim of the pending receipt (when R backs it), and the closing burn of a
    FLAT, empty, receipt-free portfolio (compiled CloseAccount's precondition, Gemini P0-1).
    SCOPE (Gemini P1-2, stated honestly): on an OPEN (non-flat), non-resolved portfolio no clause
    has a true antecedent — the kernel has no trade / close-leg relay, so `Live` proves nothing
    executable there; what holds is unique control (`canAct_unique`), control surviving every
    core event (`coreEvent_keeps_canAct`), and the withdraw clause becoming effective the moment
    the core flattens the position (`live_after_flatten`). Open-position unwind liveness is the
    satellite trade-relay obligation S6. -/
def Live (c : Ctx) (w : W) (p s : Key) : Prop :=
  ∃ a r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
    (∀ amt, coreOk w.b pf amt → step c .hookFree w (.relayWithdraw p a s amt) =
        some { w with pfl := upd w.pfl p (some { pf with capital := pf.capital - amt }),
                      b := { w.b with C := w.b.C - amt, V := w.b.V - amt, T := w.b.T - amt } }) ∧
    (pf.flags.resolved = true → pf.receipt ≤ w.b.R →
        ∃ w', step c .hookFree w (.claim p a s) = some w' ∧
          (w'.pfl p).map Pfl.capital = some (pf.capital + pf.receipt)) ∧
    (pf.flat = true → pf.capital = 0 → pf.flags.resolved = false →
        (step c .hookFree w (.burn p a s)).isSome = true)

/-- **D5a** Whoever can act can relay every owner-gated op (whatever the gate flags are). -/
theorem canAct_live (hB : Bound c w) {p s : Key} (h : canAct c w p s) : Live c w p s := by
  obtain ⟨hs, r, pf, a, hr, hp, ho, hauth⟩ := h
  obtain ⟨⟨pf', hp', _, hcl⟩, _⟩ := hB.1 p r hr
  rw [hp] at hp'; cases hp'
  refine ⟨a, r, pf, hr, hp, fun amt hok => ?_, fun hres hx => ?_, fun hfl hcap hres => ?_⟩
  · simp only [step, hr, hp]; rw [ite_eq_left ⟨hs, ho, hcl, hauth, hok.1, Or.inl rfl⟩]
  · refine ⟨{ w with
          pfl := upd w.pfl p (some { pf with capital := pf.capital + pf.receipt,
                                             flags := { pf.flags with resolved := false },
                                             receipt := 0 }),
          b := { w.b with R := w.b.R - pf.receipt, C := w.b.C + pf.receipt } }, ?_, ?_⟩
    · simp only [step, hr, hp]; rw [ite_eq_left ⟨hs, ho, hcl, hauth, hres, hx, Or.inl rfl⟩]
    · simp
  · simp only [step, hr, hp]
    rw [ite_eq_left ⟨hs, ho, hcl, hauth, hcap, hres, hfl, Or.inl rfl⟩]; rfl

/-- **D1** Exit liveness (hook-free design): under `Bound`, whoever controls a recorded portfolio
    (NFT holder, or `lastHolder` after reconcile) can withdraw any amount Thm 4a's hypotheses
    allow, for EVERY value of the gate flags. -/
theorem exit_liveness_hookFree (hB : Bound c w) {p a s : Key} {amt : Nat} {r : Rec} {pf : Pfl}
    (hr : w.recs p = some r) (hp : w.pfl p = some pf) (hh : auth w r a s) (hs : s ≠ c.E)
    (hok : coreOk w.b pf amt) :
    ∃ w', step c .hookFree w (.relayWithdraw p a s amt) = some w' ∧
      w'.pfl p = some { pf with capital := pf.capital - amt } ∧
      w'.b.C = w.b.C - amt ∧ w'.b.V = w.b.V - amt ∧ w'.b.T = w.b.T - amt ∧ w'.b.I = w.b.I := by
  obtain ⟨⟨pf', hp', ho, hcl⟩, _⟩ := hB.1 p r hr
  rw [hp] at hp'; cases hp'
  exact ⟨_, relayWithdraw_hookFree_eq hr hp ho hcl hh hs hok.1, upd_same _ _ _, rfl, rfl, rfl, rfl⟩

/-- **D1 (NFT form)** The holder of a live NFT exits. -/
theorem exit_liveness_holder (hB : Bound c w) {p a s : Key} {amt : Nat} {r : Rec} {pf : Pfl}
    (hr : w.recs p = some r) (hrec : r.recovered = false) (hp : w.pfl p = some pf)
    (hh : holds w r.mint a s) (hs : s ≠ c.E) (hok : coreOk w.b pf amt) :
    ∃ w', step c .hookFree w (.relayWithdraw p a s amt) = some w' ∧
      w'.pfl p = some { pf with capital := pf.capital - amt } ∧
      w'.b.C = w.b.C - amt ∧ w'.b.V = w.b.V - amt ∧ w'.b.T = w.b.T - amt ∧ w'.b.I = w.b.I :=
  exit_liveness_hookFree hB hr hp (Or.inr ⟨hrec, hh⟩) hs hok

/-- **D5** No stranding (restated, no `coreOk` escape hatch): for EVERY recorded portfolio there
    is a state `w'` — `w` itself, or `w` after the permissionless reconcile of a directly burned
    NFT — with the same portfolios and buckets, in which `lastHolder` is the UNIQUE party that can
    act and it can relay every owner-gated op (withdraw / claim the pending receipt / close).
    Holds for open positions too (nothing is paid out; control is rebound).
    Assumes, as the model does, that every key other than `E` can sign (M13). -/
theorem no_stranding (hB : Bound c w) {p : Key} {r : Rec} {pf : Pfl}
    (hr : w.recs p = some r) (hp : w.pfl p = some pf) :
    ∃ w', (w' = w ∨ (r.recovered = false ∧ supply (w.tok r.mint) = 0 ∧
              step c .hookFree w (.reconcile p) = some w')) ∧
      Bound c w' ∧ w'.pfl = w.pfl ∧ w'.b = w.b ∧
      (∀ s, canAct c w' p s ↔ s = r.lastHolder) ∧ Live c w' p r.lastHolder := by
  obtain ⟨⟨pf0, hp0, _, hcl⟩, hlE, hlive⟩ := hB.1 p r hr
  rw [hp] at hp0; cases hp0
  rcases Bool.eq_false_or_eq_true r.recovered with hrec | hrec
  · have hact := canAct_recovered hB hr hrec
    exact ⟨w, Or.inl rfl, hB, rfl, rfl, hact, canAct_live hB ((hact _).2 rfl)⟩
  · obtain ⟨_, ⟨_, hs, _, _⟩, _⟩ := hlive hrec
    rcases Nat.lt_or_ge (supply (w.tok r.mint)) 1 with h0 | h1
    · have h0' : supply (w.tok r.mint) = 0 := by omega
      have hstep : step c .hookFree w (.reconcile p) = some (reconciled w p r) := by
        simp only [step, hr, hp]; rw [ite_eq_left ⟨hrec, h0', hcl, Or.inl rfl⟩]
      have hB' := bound_preserved hB hstep
      have hr' : (reconciled w p r).recs p = some { r with recovered := true } := upd_same _ _ _
      have hact := canAct_recovered hB' hr' rfl
      exact ⟨_, Or.inr ⟨hrec, h0', hstep⟩, hB', rfl, rfl, hact, canAct_live hB' ((hact _).2 rfl)⟩
    · obtain ⟨a, ha⟩ := lastHolder_is_holder hB hr hrec (by omega)
      have hmir := ownership_mirror hB hr hrec
      have hl : canAct c w p r.lastHolder := (hmir.1 _).2 ⟨hlE.1, a, ha⟩
      have hact : ∀ s, canAct c w p s ↔ s = r.lastHolder :=
        fun s => ⟨fun hs' => hmir.2 _ _ hs' hl, fun e => e ▸ hl⟩
      exact ⟨w, Or.inl rfl, hB, rfl, rfl, hact, canAct_live hB hl⟩

/-- **D5b (nothing unreachable)** Every escrowed portfolio is either controlled (D5: a unique key,
    possibly after the permissionless reconcile, can relay every owner-gated op on it), or it is
    a CLOSED, EMPTY portfolio with no pending receipt that stays exactly so forever (no deposit
    can ever land in it). In particular after a satellite burn or reconcile no capital and no
    receipt is unreachable. -/
theorem no_unreachable (hB : Bound c w) {p : Key} {pf : Pfl} (hp : w.pfl p = some pf)
    (ho : pf.owner = c.E) :
    (∃ r, w.recs p = some r ∧ ∃ w', (w' = w ∨ step c .hookFree w (.reconcile p) = some w') ∧
        w'.pfl = w.pfl ∧ w'.b = w.b ∧ (∀ s, canAct c w' p s ↔ s = r.lastHolder) ∧
        Live c w' p r.lastHolder) ∨
    (w.recs p = none ∧ pf.closed = true ∧ pf.capital = 0 ∧ pf.flags.resolved = false ∧
        pf.flat = true ∧ ∀ md ops w', run c md w ops = some w' → w'.pfl p = some pf) := by
  cases hr : w.recs p with
  | some r =>
    obtain ⟨w', hw, _, h1, h2, h3, h4⟩ := no_stranding hB hr hp
    exact Or.inl ⟨r, rfl, w', hw.imp id (fun h => h.2.2), h1, h2, h3, h4⟩
  | none =>
    obtain ⟨hcl, hcap, hres, hfl⟩ := hB.2 p pf hp ho hr
    exact Or.inr ⟨rfl, hcl, hcap, hres, hfl, fun _ _ _ h => run_closed_frozen hp hcl h⟩

/-- **D5c (after burn)** A satellite burn leaves the portfolio closed, empty, receipt-free and
    record-less, and frozen for every later run. -/
theorem after_burn_closed {p a s : Key} {w' : W} (h : step c md w (.burn p a s) = some w') :
    ∃ pf', w'.pfl p = some pf' ∧ pf'.closed = true ∧ pf'.capital = 0 ∧
      pf'.flags.resolved = false ∧ pf'.flat = true ∧ w'.recs p = none ∧
      ∀ md' ops w'', run c md' w' ops = some w'' → w''.pfl p = some pf' := by
  obtain ⟨_, pf, _, _, ⟨_, _, _, _, hcap, hres, hfl, _⟩, rfl⟩ := burn_spec h
  exact ⟨_, upd_same _ _ _, rfl, hcap, hres, hfl, upd_same _ _ _,
    fun _ _ _ hrun => run_closed_frozen (upd_same _ _ _) rfl hrun⟩

/-- **D5d (after reconcile)** Reconcile moves nothing (portfolios and buckets identical) and
    leaves `lastHolder` as the unique party, able to relay every owner-gated op. -/
theorem after_reconcile_rebound (hB : Bound c w) {p : Key} {r : Rec} {w' : W}
    (hr : w.recs p = some r) (h : step c md w (.reconcile p) = some w') :
    w'.pfl = w.pfl ∧ w'.b = w.b ∧ (∀ s, canAct c w' p s ↔ s = r.lastHolder) ∧
      Live c w' p r.lastHolder := by
  have hB' := bound_preserved hB h
  obtain ⟨r0, _, hr0, _, _, rfl⟩ := reconcile_spec h
  rw [hr] at hr0; cases hr0
  have hr' : (reconciled w p r).recs p = some { r with recovered := true } := upd_same _ _ _
  have hact := canAct_recovered hB' hr' rfl
  exact ⟨rfl, rfl, hact, canAct_live hB' ((hact _).2 rfl)⟩

/-- **P2-1 (Gemini)** Under `Bound` nobody acts as the zero pubkey: a recovered binding has
    `lastHolder ≠ 0` (`RecOk`), and the holder of a live NFT IS the recorded `lastHolder`. -/
theorem canAct_ne_zero (hB : Bound c w) {p s : Key} (h : canAct c w p s) : s ≠ 0 := by
  obtain ⟨_, r, _, a, hr, _, _, hauth⟩ := h
  obtain ⟨_, ⟨_, hl0⟩, hlive⟩ := hB.1 p r hr
  rcases hauth with ⟨_, e⟩ | ⟨hrec, hh⟩
  · rw [e]; exact hl0
  · obtain ⟨_, ⟨hnd, hs, hex, _⟩, _⟩ := hlive hrec
    have h1 : supply (w.tok r.mint) = 1 := by
      have := le_sum_of_mem (w.tok r.mint).accts (w.tok r.mint).bal hh.1
      unfold supply at hs ⊢; rw [hh.2.2.2] at this; omega
    obtain ⟨a', ha', ho', _, hb'⟩ := hex h1
    have := holder_unique (w.tok r.mint) hnd hs hh.1 hh.2.2.2 ha' hb'
    subst this
    rw [← hh.2.1, ho']; exact hl0

/-- Control is a function of records and tokens only: any step that keeps both keeps every
    controller (portfolio owners are never rewritten — `step_pfl_shape`). -/
theorem step_keeps_canAct {op : Op} {p s : Key} {w' : W} (h : step c md w op = some w')
    (hrecs : w'.recs = w.recs) (htok : w'.tok = w.tok) (hc : canAct c w p s) :
    canAct c w' p s := by
  obtain ⟨hs, r, pf, a, hr, hp, ho, hauth⟩ := hc
  have hown : ∃ pf', w'.pfl p = some pf' ∧ pf'.owner = pf.owner := by
    rcases step_pfl_shape h with e | ⟨q, v, e, hq⟩
    · exact ⟨pf, by rw [e, hp], rfl⟩
    · by_cases epq : p = q
      · subst epq
        rcases hq with hn | ⟨pf0, hp0, _, hv⟩
        · rw [hp] at hn; cases hn
        · rw [hp] at hp0; cases hp0; exact ⟨v, by rw [e, upd_same], hv⟩
      · exact ⟨pf, by rw [e, upd_ne _ _ epq, hp], rfl⟩
  obtain ⟨pf', hp', ho'⟩ := hown
  refine ⟨hs, r, pf', a, by rw [hrecs]; exact hr, hp', ho'.trans ho, ?_⟩
  unfold auth holds at hauth ⊢; rw [htok]; exact hauth

/-- **P1-2 (Gemini)** No core event (trade, liquidation, resolution, lock — adversarial) can take
    control away: whoever controls `p` before still controls it after. -/
theorem coreEvent_keeps_canAct {p q s : Key} {f : Flags} {rc : Nat} {fl : Bool} {w' : W}
    (h : step c md w (.coreEvent q f rc fl) = some w') (hc : canAct c w p s) : canAct c w' p s := by
  have h' := h
  obtain ⟨_, _, _, rfl⟩ := coreEvent_spec h
  exact step_keeps_canAct h' rfl rfl hc

/-- **P1-2 (Gemini) — open positions, honest form.** On an open position `Live`'s clauses are
    vacuous (see `Live`). What the kernel proves: the moment the core flattens the position
    (close-leg / liquidation / resolution: a `coreEvent` with `fl = true`), the SAME controller
    still controls it and Thm 4a's hypothesis collapses to Op 7's guard, so the withdraw clause
    of `Live` is effective for every amount Op 7 allows. Unwinding an open position through the
    satellite (trade relay) is satellite obligation S6, not claimed here. -/
theorem live_after_flatten (hB : Bound c w) {p s : Key} {f : Flags} {rc : Nat} {w' : W}
    (hc : canAct c w p s) (h : step c md w (.coreEvent p f rc true) = some w') :
    ∃ pf', w'.pfl p = some pf' ∧ pf'.flat = true ∧ canAct c w' p s ∧ Live c w' p s ∧
      ∀ amt, op7Guard w'.b pf' amt → coreOk w'.b pf' amt := by
  have hB' := bound_preserved hB h
  have hc' := coreEvent_keeps_canAct h hc
  obtain ⟨pf0, _, _, rfl⟩ := coreEvent_spec h
  exact ⟨_, upd_same _ _ _, rfl, hc', canAct_live hB' hc', fun _ hg => ⟨hg, rfl⟩⟩

/-- The scope statement itself: Thm 4a's liveness hypothesis never holds on an open position. -/
theorem coreOk_needs_flat {b : Buckets} {pf : Pfl} {amt : Nat} (hfl : pf.flat = false) :
    ¬ coreOk b pf amt := fun h => by rw [h.2] at hfl; cases hfl

end Mirror

/-! ===========================================================================
    PART E3 / F — live mints cannot be re-minted; pinned hook; unsignable escrow; no key
    =========================================================================== -/

section PinZeroKey
variable {c : Ctx} {md : Mode} {w : W}

/-- **E3** A live record's mint can be neither re-created nor minted into. -/
theorem live_mint_not_remintable (hB : Bound c w) {p : Key} {r : Rec} (hr : w.recs p = some r)
    (hrec : r.recovered = false) (a s : Key) :
    step c md w (.advMint r.mint a s) = none ∧ step c md w (.advMintTo r.mint a) = none := by
  have hc := ((hB.1 p r hr).2.2 hrec).1
  constructor
  · cases h : step c md w (.advMint r.mint a s) with
    | none => rfl
    | some _ => obtain ⟨⟨hn, _⟩, _⟩ := advMint_spec h; rw [hc] at hn; cases hn
  · cases h : step c md w (.advMintTo r.mint a) with
    | none => rfl
    | some _ =>
      obtain ⟨cf, hcf, ⟨hma, _⟩, _⟩ := advMintTo_spec h
      rw [hc] at hcf; cases hcf; exact absurd rfl hma

/-- **F1** While a record's NFT is live its mint config is exactly `pinned`: hook program = the
    satellite, NO TransferHook authority and NO MetadataPointer authority (V2.2 #184 (3.1): the
    hook program id can never be repointed), close / freeze authority = the PDA `E`, no mint
    authority. (Corrected per Gemini P1-4: the previous `hookAuth = E` misstated `99373bd`.) -/
theorem cfg_pinned_while_live (hB : Bound c w) {p : Key} {r : Rec} (hr : w.recs p = some r)
    (hrec : r.recovered = false) : w.cfg r.mint = some ⟨c.SAT, none, none, c.E, c.E, none⟩ :=
  ((hB.1 p r hr).2.2 hrec).1

/-- **F2** The escrow PDA can never be the signer of any signer-gated step (the transfer step
    has no signer in the model; its source owner is required ≠ `E`). -/
theorem escrow_unsignable (p m a o : Key) (amt : Nat) :
    step c md w (.mint p m a c.E) = none ∧ step c md w (.burn p a c.E) = none ∧
    step c md w (.relayWithdraw p a c.E amt) = none ∧ step c md w (.claim p a c.E) = none ∧
    step c md w (.directBurn m a c.E) = none ∧ step c md w (.advMint m a c.E) = none ∧
    step c md w (.setOwner m a o c.E) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases h : step c md w (.mint p m a c.E) with
    | none => rfl
    | some _ => exact absurd rfl (mint_spec h).1.1
  · cases h : step c md w (.burn p a c.E) with
    | none => rfl
    | some _ => obtain ⟨_, _, _, _, ⟨hs, _⟩, _⟩ := burn_spec h; exact absurd rfl hs
  · cases h : step c md w (.relayWithdraw p a c.E amt) with
    | none => rfl
    | some _ => obtain ⟨_, _, _, _, ⟨hs, _⟩, _⟩ := relayWithdraw_spec h; exact absurd rfl hs
  · cases h : step c md w (.claim p a c.E) with
    | none => rfl
    | some _ => obtain ⟨_, _, _, _, ⟨hs, _⟩, _⟩ := claim_spec h; exact absurd rfl hs
  · cases h : step c md w (.directBurn m a c.E) with
    | none => rfl
    | some _ => obtain ⟨⟨_, _, hs, _⟩, _⟩ := directBurn_spec h; exact absurd rfl hs
  · cases h : step c md w (.advMint m a c.E) with
    | none => rfl
    | some _ => obtain ⟨⟨_, hs⟩, _⟩ := advMint_spec h; exact absurd rfl hs
  · cases h : step c md w (.setOwner m a o c.E) with
    | none => rfl
    | some _ => obtain ⟨⟨_, _, hs, _⟩, _⟩ := setOwner_spec h; exact absurd rfl hs

theorem isSome_ite {α : Type} {q : Prop} [Decidable q] (x : α) :
    (if q then some x else none).isSome = decide q := by
  by_cases hq : q <;> simp [hq]

theorem auth_congr {r : Rec} {a s1 s2 : Key}
    (hH : holds w r.mint a s1 ↔ holds w r.mint a s2)
    (hR : r.recovered = true → (s1 = r.lastHolder ↔ s2 = r.lastHolder)) :
    auth w r a s1 ↔ auth w r a s2 := by
  unfold auth
  constructor
  · rintro (⟨h, e⟩ | ⟨h, hh⟩)
    · exact Or.inl ⟨h, (hR h).1 e⟩
    · exact Or.inr ⟨h, hH.1 hh⟩
  · rintro (⟨h, e⟩ | ⟨h, hh⟩)
    · exact Or.inl ⟨h, (hR h).2 e⟩
    · exact Or.inr ⟨h, hH.2 hh⟩

/-- **F3 (noninterference form)** Two signers (neither the PDA, neither zero) with the same NFT
    holdings and the same recovered bindings get exactly the same enabledness for every
    signer-gated satellite op. (Kept as a lemma; the positive form is F3+ below. The model has no
    admin / strategist / operator op at all, so "no privileged key" is structural here; the real
    check is satellite-stage + M10.) -/
theorem no_privileged_key {p m a s1 s2 : Key} {amt : Nat}
    (h1 : s1 ≠ c.E) (h2 : s2 ≠ c.E) (h10 : s1 ≠ 0) (h20 : s2 ≠ 0)
    (hH : ∀ m', holds w m' a s1 ↔ holds w m' a s2)
    (hR : ∀ r, w.recs p = some r → r.recovered = true → (s1 = r.lastHolder ↔ s2 = r.lastHolder)) :
    (step c md w (.relayWithdraw p a s1 amt)).isSome =
        (step c md w (.relayWithdraw p a s2 amt)).isSome ∧
    (step c md w (.claim p a s1)).isSome = (step c md w (.claim p a s2)).isSome ∧
    (step c md w (.burn p a s1)).isSome = (step c md w (.burn p a s2)).isSome ∧
    (step c md w (.mint p m a s1)).isSome = (step c md w (.mint p m a s2)).isSome := by
  have hA : ∀ r, w.recs p = some r → (auth w r a s1 ↔ auth w r a s2) :=
    fun r hr => auth_congr (hH r.mint) (hR r hr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [step]
    split
    · next r pf hr _ =>
      rw [isSome_ite, isSome_ite]
      exact decide_eq_decide.mpr
        ⟨fun ⟨_, g2, g3, g4, g5⟩ => ⟨h2, g2, g3, (hA r hr).1 g4, g5⟩,
         fun ⟨_, g2, g3, g4, g5⟩ => ⟨h1, g2, g3, (hA r hr).2 g4, g5⟩⟩
    · rfl
  · simp only [step]
    split
    · next r pf hr _ =>
      rw [isSome_ite, isSome_ite]
      exact decide_eq_decide.mpr
        ⟨fun ⟨_, g2, g3, g4, g5⟩ => ⟨h2, g2, g3, (hA r hr).1 g4, g5⟩,
         fun ⟨_, g2, g3, g4, g5⟩ => ⟨h1, g2, g3, (hA r hr).2 g4, g5⟩⟩
    · rfl
  · simp only [step]
    split
    · next r pf hr _ =>
      rw [isSome_ite, isSome_ite]
      exact decide_eq_decide.mpr
        ⟨fun ⟨_, g2, g3, g4, g5⟩ => ⟨h2, g2, g3, (hA r hr).1 g4, g5⟩,
         fun ⟨_, g2, g3, g4, g5⟩ => ⟨h1, g2, g3, (hA r hr).2 g4, g5⟩⟩
    · rfl
  · simp only [step]
    rw [isSome_ite, isSome_ite]
    exact decide_eq_decide.mpr
      ⟨fun ⟨_, _, g3, g4, g5⟩ => ⟨h2, h20, g3, g4, g5⟩,
       fun ⟨_, _, g3, g4, g5⟩ => ⟨h1, h10, g3, g4, g5⟩⟩

/-- **F3+ (positive form)** Every successful owner-gated relay (withdraw, claim, burn) was signed
    by a party that `canAct` on that portfolio — under `Bound`, THE unique controller (B8/D5). -/
theorem relay_requires_canAct {p a s : Key} {amt : Nat} {w' : W} :
    (step c md w (.relayWithdraw p a s amt) = some w' → canAct c w p s) ∧
    (step c md w (.claim p a s) = some w' → canAct c w p s) ∧
    (step c md w (.burn p a s) = some w' → canAct c w p s) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, pf, hr, hp, ⟨hs, ho, _, hauth, _⟩, _⟩ := relayWithdraw_spec h
    exact ⟨hs, r, pf, a, hr, hp, ho, hauth⟩
  · obtain ⟨r, pf, hr, hp, ⟨hs, ho, _, hauth, _⟩, _⟩ := claim_spec h
    exact ⟨hs, r, pf, a, hr, hp, ho, hauth⟩
  · obtain ⟨r, pf, hr, hp, ⟨hs, ho, _, hauth, _⟩, _⟩ := burn_spec h
    exact ⟨hs, r, pf, a, hr, hp, ho, hauth⟩

/-- **F3+ (unique controller)** Under `Bound`, the signer of any successful owner-gated relay is
    the only party that can act on that portfolio. -/
theorem relay_only_by_controller (hB : Bound c w) {p a s : Key} {amt : Nat} {w' : W}
    (h : step c md w (.relayWithdraw p a s amt) = some w' ∨ step c md w (.claim p a s) = some w' ∨
      step c md w (.burn p a s) = some w') :
    canAct c w p s ∧ ∀ s', canAct c w p s' → s' = s := by
  have hc : canAct c w p s := by
    rcases h with h | h | h
    · exact relay_requires_canAct.1 h
    · exact (relay_requires_canAct (amt := amt)).2.1 h
    · exact (relay_requires_canAct (amt := amt)).2.2 h
  exact ⟨hc, fun s' hs' => canAct_unique hB hs' hc⟩

end PinZeroKey

/-! ===========================================================================
    PART G — isolation footprint
    =========================================================================== -/

/-- The portfolio / record an op may write. -/
def Op.pflKey : Op → Option Key
  | .mint p _ _ _ | .transfer p _ _ _ | .spoofExec p _ | .burn p _ _ | .reconcile p
  | .relayWithdraw p _ _ _ | .claim p _ _ | .coreClaim p | .deposit p _ | .crank p
  | .coreEvent p _ _ _ => some p
  | _ => none

/-- The mint an op names explicitly (burn / reconcile write the mint of their own record). -/
def Op.mintKey : Op → Option Key
  | .mint _ m _ _ | .openAcct m _ _ _ | .transfer _ m _ _ | .setOwner m _ _ _
  | .plainTransfer m _ _ | .spoofExec _ m | .directBurn m _ _ | .advMint m _ _
  | .advMintTo m _ => some m
  | _ => none

section Footprint
variable {c : Ctx} {md : Mode} {w w' : W}

theorem ne_of_some_ne {a b : Key} (h : some a ≠ some b) : a ≠ b := fun e => h (e ▸ rfl)

/-- **G1** Footprint: an NFT op writes only its own portfolio / record and its own mint (for
    burn / reconcile: the mint of the record it closes). Every other user's portfolio (incl. its
    receipt), record, token ledger and mint config is untouched. -/
theorem footprint {op : Op} (h : step c md w op = some w') :
    (∀ q, op.pflKey ≠ some q → w'.pfl q = w.pfl q ∧ w'.recs q = w.recs q) ∧
    (∀ m, op.mintKey ≠ some m →
      (∀ p r, op.pflKey = some p → w.recs p = some r → r.mint ≠ m) →
      w'.tok m = w.tok m ∧ w'.cfg m = w.cfg m) := by
  cases op with
  | mint p m0 a s =>
    obtain ⟨_, rfl⟩ := mint_spec h
    refine ⟨fun q hq => ?_, fun m hm _ => ?_⟩
    · have e := ne_of_some_ne hq; simp [upd_ne _ _ (Ne.symm e)]
    · have e := ne_of_some_ne hm; simp [upd_ne _ _ (Ne.symm e)]
  | openAcct m0 a o im =>
    obtain ⟨_, rfl⟩ := openAcct_spec h
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun m hm _ => ?_⟩
    have e := ne_of_some_ne hm; simp [upd_ne _ _ (Ne.symm e)]
  | transfer p m0 src dst =>
    obtain ⟨_, _, _, _, _, rfl⟩ := transfer_spec h
    refine ⟨fun q hq => ?_, fun m hm _ => ?_⟩
    · have e := ne_of_some_ne hq; simp [upd_ne _ _ (Ne.symm e)]
    · have e := ne_of_some_ne hm; simp [upd_ne _ _ (Ne.symm e)]
  | setOwner m0 a o s =>
    obtain ⟨_, rfl⟩ := setOwner_spec h
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun m hm _ => ?_⟩
    have e := ne_of_some_ne hm; simp [upd_ne _ _ (Ne.symm e)]
  | plainTransfer m0 src dst =>
    obtain ⟨_, rfl⟩ := plainTransfer_spec h
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun m hm _ => ?_⟩
    have e := ne_of_some_ne hm; simp [upd_ne _ _ (Ne.symm e)]
  | spoofExec p m0 =>
    rw [spoofExec_spec h]; exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | directBurn m0 a s =>
    obtain ⟨_, rfl⟩ := directBurn_spec h
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun m hm _ => ?_⟩
    have e := ne_of_some_ne hm; simp [upd_ne _ _ (Ne.symm e)]
  | burn p a s =>
    obtain ⟨r0, _, hr0, _, _, rfl⟩ := burn_spec h
    refine ⟨fun q hq => ?_, fun m _ hrm => ?_⟩
    · have e := ne_of_some_ne hq; simp [upd_ne _ _ (Ne.symm e)]
    · exact burnTok_at (Or.inr (hrm p r0 rfl hr0))
  | reconcile p =>
    obtain ⟨r0, _, hr0, _, _, rfl⟩ := reconcile_spec h
    refine ⟨fun q hq => ?_, fun m _ hrm => ?_⟩
    · have e := ne_of_some_ne hq; simp [reconciled, upd_ne _ _ (Ne.symm e)]
    · have e := hrm p r0 rfl hr0; simp [reconciled, upd_ne _ _ (Ne.symm e)]
  | relayWithdraw p a s amt =>
    obtain ⟨_, _, _, _, _, rfl⟩ := relayWithdraw_spec h
    refine ⟨fun q hq => ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
    have e := ne_of_some_ne hq; simp [upd_ne _ _ (Ne.symm e)]
  | claim p a s =>
    obtain ⟨_, _, _, _, _, rfl⟩ := claim_spec h
    refine ⟨fun q hq => ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
    have e := ne_of_some_ne hq; simp [upd_ne _ _ (Ne.symm e)]
  | coreClaim p =>
    obtain ⟨_, _, _, rfl⟩ := coreClaim_spec h
    refine ⟨fun q hq => ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
    have e := ne_of_some_ne hq; simp [upd_ne _ _ (Ne.symm e)]
  | sweep dust toI orphan =>
    obtain ⟨_, rfl⟩ := sweep_spec h; exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | deposit p amt =>
    obtain ⟨_, _, _, rfl⟩ := deposit_spec h
    refine ⟨fun q hq => ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
    have e := ne_of_some_ne hq; simp [upd_ne _ _ (Ne.symm e)]
  | crank p =>
    obtain ⟨_, _, _, rfl⟩ := crank_spec h
    refine ⟨fun q hq => ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
    have e := ne_of_some_ne hq; simp [upd_ne _ _ (Ne.symm e)]
  | coreEvent p f rc fl =>
    obtain ⟨_, _, _, rfl⟩ := coreEvent_spec h
    refine ⟨fun q hq => ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
    have e := ne_of_some_ne hq; simp [upd_ne _ _ (Ne.symm e)]
  | donate d => rw [donate_spec h]; exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | advMint m0 a s =>
    obtain ⟨_, rfl⟩ := advMint_spec h
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun m hm _ => ?_⟩
    have e := ne_of_some_ne hm; simp [upd_ne _ _ (Ne.symm e)]
  | advMintTo m0 a =>
    obtain ⟨_, _, _, rfl⟩ := advMintTo_spec h
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun m hm _ => ?_⟩
    have e := ne_of_some_ne hm; simp [upd_ne _ _ (Ne.symm e)]

end Footprint

/-! ===========================================================================
    PART D7 — V2.2-ONLY leg-eligibility decision (not part of the port model, which has no legs)
    =========================================================================== -/

/-- A V2.2 portfolio leg, reduced to what `verify_bound_leg` / `emergency_burn_ok` read. -/
structure Leg where
  active     : Bool
  assetIndex : Nat
  marketId   : Nat
  basis      : Int
deriving DecidableEq, Repr

/-- `active_leg_slot_for_asset`: the first active leg for the asset. -/
def activeLeg (legs : List Leg) (ai : Nat) : Option Leg :=
  legs.find? (fun l => l.active && l.assetIndex == ai)

/-- `verify_bound_leg`: an active leg for the asset carrying the minted market id. -/
def verifyBoundLeg (legs : List Leg) (ai mid : Nat) : Bool :=
  match activeLeg legs ai with
  | none => false
  | some l => l.marketId == mid

/-- `emergency_burn_ok`: no active leg, or a different (reused-slot) market id, or flat. -/
def emergencyBurnOk (legs : List Leg) (ai mid : Nat) : Bool :=
  match activeLeg legs ai with
  | none => true
  | some l => l.marketId != mid || l.basis == 0

/-- **D7 (V2.2 only)** The V2.2 leg-eligibility checks of Burn (`verify_bound_leg`) and
    EmergencyBurn (`emergency_burn_ok`) never jointly refuse. (This covers ONLY the leg check;
    Burn / EmergencyBurn also need the holder proof and the unwrap CPI.) -/
theorem bound_leg_or_emergency (legs : List Leg) (ai mid : Nat) :
    verifyBoundLeg legs ai mid = true ∨ emergencyBurnOk legs ai mid = true := by
  unfold verifyBoundLeg emergencyBurnOk
  cases activeLeg legs ai with
  | none => exact Or.inr rfl
  | some l =>
    by_cases e : l.marketId = mid
    · exact Or.inl (by simp [e])
    · exact Or.inr (by simp [e])

example : verifyBoundLeg [⟨true, 9, 100, 500⟩] 9 100 = true ∧
    emergencyBurnOk [⟨true, 9, 100, 500⟩] 9 100 = false ∧
    emergencyBurnOk [⟨true, 9, 205, 9999⟩] 9 100 = true ∧
    verifyBoundLeg [] 9 100 = false ∧ emergencyBurnOk [] 9 100 = true := by decide

/-! ===========================================================================
    PART C5 — bridge to the compiled core state
    =========================================================================== -/

/-- The compiled core state as buckets, read from the real bytes on `Chain`: the dex account at
    `df.dexKey` (`DexOff` bucket fields) and the SPL vault token account at `df.vaultTokKey`
    (`amount`). Total readers (`Chain.acctOrEmpty`). -/
def bucketsOf (df : Percolator.Verify.DeploymentFacts) (c : LeanSVM.Verify.Chain) : Buckets :=
  { C := ChainBuckets.chainDexC df c, I := ChainBuckets.chainDexI df c,
    R := ChainBuckets.chainDexR df c, F := ChainBuckets.chainDexF df c,
    V := ChainBuckets.chainDexV df c, T := ChainBuckets.chainSplVaultBalance df c }

/-- **C5 (bridge)** Every compiled core state satisfying upstream's 4-bucket
    `Spec.ChainDexConserved` (part of `Promises.ChainGlobalInv`, preserved over every
    `PercolatorAgaveTrace` step) satisfies the abstract `Inv`, so NftMath's `Inv`-preservation
    (C1/C2) starts from the real core invariant. This is a bridge, not a tie: "relay step ≙ compiled
    Op 7 on `bucketsOf`" is satellite obligation S2. -/
theorem bucketsOf_inv {df : Percolator.Verify.DeploymentFacts} {c : LeanSVM.Verify.Chain}
    (h : Percolator.Verify.Spec.ChainDexConserved df c) : Inv (bucketsOf df c) :=
  ChainBuckets.chainDexConserved_readers h

/-- **C5-trace (re-based on 87290e9e)** Trace-level form: from any start state satisfying upstream's
    `Promises.ChainGlobalInv`, `Inv (bucketsOf df cₙ)` holds at EVERY `PercolatorAgaveTrace` end
    state. Hypotheses are exactly those of `PercolatorAgaveTrace.preserves_globalInv`; the proof goes
    through the dex-only theorem `ChainBuckets.chainDexConserved_trace_dexOnly` (only
    `ChainDexConserved` of the start is used). -/
theorem bucketsOf_inv_trace
    (df : Percolator.Verify.DeploymentFacts) {vaultBump : UInt8}
    (tcb : Percolator.Verify.PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : LeanSVM.Verify.Pubkey → Prop}
    {c₀ cₙ : LeanSVM.Verify.Chain}
    (hAvoid : Percolator.Verify.Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hInv₀ : Percolator.Verify.Promises.ChainGlobalInv df c₀)
    (hTr : Percolator.Verify.Promises.PercolatorAgaveTrace df tcb allowedSigners
      allowedInboundPdas c₀ cₙ) :
    Inv (bucketsOf df cₙ) :=
  bucketsOf_inv (ChainBuckets.chainDexConserved_trace_dexOnly df tcb hAvoid hInv₀.1 hTr)

/-- Non-vacuity of the trace hypotheses on the concrete mainnet-key witness and the real mainnet
    inbound-PDA set. -/
theorem bucketsOf_inv_trace_nonvacuous :
    Percolator.Verify.Promises.ChainGlobalInv
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain ∧
    Percolator.Verify.Promises.InboundPdasAvoidVault
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts
      Percolator.Verify.MainnetFacts.mainnetAllowedInboundPdas :=
  ⟨ChainBuckets.wChain_globalInv, ChainBuckets.mainnet_inboundAvoidVault⟩

/-- **C5-trace (dex-only)** Same conclusion as `bucketsOf_inv_trace`, from a start state that
    needs only `Spec.ChainDexConserved` (no receipt bounds, no S1(a) ADL invariants; on 87290e9e
    there is no `rewardBps` side condition): `ChainBuckets.chainDexConserved_trace_dexOnly`. -/
theorem bucketsOf_inv_trace_dexOnly
    (df : Percolator.Verify.DeploymentFacts) {vaultBump : UInt8}
    (tcb : Percolator.Verify.PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : LeanSVM.Verify.Pubkey → Prop}
    {c₀ cₙ : LeanSVM.Verify.Chain}
    (hAvoid : Percolator.Verify.Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hCons₀ : Percolator.Verify.Spec.ChainDexConserved df c₀)
    (hTr : Percolator.Verify.Promises.PercolatorAgaveTrace df tcb allowedSigners
      allowedInboundPdas c₀ cₙ) :
    Inv (bucketsOf df cₙ) :=
  bucketsOf_inv (ChainBuckets.chainDexConserved_trace_dexOnly df tcb hAvoid hCons₀ hTr)

/-- `bucketsOf_inv_trace` re-derived through the dex-only theorem (`ChainGlobalInv` start). -/
theorem bucketsOf_inv_trace_of_dexOnly
    (df : Percolator.Verify.DeploymentFacts) {vaultBump : UInt8}
    (tcb : Percolator.Verify.PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : LeanSVM.Verify.Pubkey → Prop}
    {c₀ cₙ : LeanSVM.Verify.Chain}
    (hAvoid : Percolator.Verify.Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hInv₀ : Percolator.Verify.Promises.ChainGlobalInv df c₀)
    (hTr : Percolator.Verify.Promises.PercolatorAgaveTrace df tcb allowedSigners
      allowedInboundPdas c₀ cₙ) :
    Inv (bucketsOf df cₙ) :=
  bucketsOf_inv_trace_dexOnly df tcb hAvoid hInv₀.1 hTr

/-- Non-vacuity (and strictness) of the dex-only trace hypotheses: on `ChainBuckets.wChainR`
    (mainnet dex / vault / USDC keys plus one live market with `maxFrontBps > BPS_DEN`) the dex-only start holds,
    the full `ChainGlobalInv` does NOT, the real mainnet inbound-PDA side condition holds, and the
    bridged buckets satisfy `Inv`. The same start also holds on `ChainBuckets.wChain`. -/
theorem bucketsOf_inv_trace_dexOnly_nonvacuous :
    Percolator.Verify.Spec.ChainDexConserved
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChainR ∧
    ¬ Percolator.Verify.Promises.ChainGlobalInv
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChainR ∧
    Percolator.Verify.Promises.InboundPdasAvoidVault
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts
      Percolator.Verify.MainnetFacts.mainnetAllowedInboundPdas ∧
    Inv (bucketsOf Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChainR) ∧
    ChainBuckets.ChainDexOnlyInv
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain :=
  ⟨ChainBuckets.wChainR_dexOnlyInv,
   ChainBuckets.wChainR_not_globalInv, ChainBuckets.mainnet_inboundAvoidVault,
   bucketsOf_inv ChainBuckets.wChainR_dexOnlyInv, ChainBuckets.wChain_dexOnlyInv⟩

/-- **C5 non-vacuity**: on the concrete `ChainBuckets.wChain` (real mainnet dex / vault / USDC keys,
    `mainnetDeploymentFacts`) `ChainDexConserved` holds and the bridged buckets are non-trivial. -/
theorem bucketsOf_inv_nonvacuous :
    Percolator.Verify.Spec.ChainDexConserved
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain ∧
    bucketsOf Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain =
      ⟨100, 50, 30, 20, 200, 250⟩ ∧
    Inv (bucketsOf Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ChainBuckets.wChain_readers
  refine ⟨ChainBuckets.wChain_dexConserved, ?_, bucketsOf_inv ChainBuckets.wChain_dexConserved⟩
  simp only [bucketsOf, h1, h2, h3, h4, h5, h6]

/-! #### Option B (comparison only): the pre-74d0e1ba five-bucket form, `S` read as 0

  Kept side by side so the old bridge statements can be compared with Option A. Upstream 74d0e1ba
  has no `S` field, so `bucketsOf5` reads `S := 0`; `inv5_iff_inv` shows the invariants agree.
  (Only the bridge is duplicated; the satellite step model itself is four-bucket, because the
  compiled sweep's old `S` sink is now `F`.) -/

/-- Pre-74d0e1ba five-bucket record (`S` = the deleted `totalSurplus`). -/
structure Buckets5 where
  C : Nat
  I : Nat
  R : Nat
  S : Nat
  F : Nat
  V : Nat
  T : Nat
deriving DecidableEq, Repr

/-- Pre-74d0e1ba conservation form: `C + I + R + S + F = V ∧ V ≤ T_actual`. -/
def Inv5 (b : Buckets5) : Prop := b.C + b.I + b.R + b.S + b.F = b.V ∧ b.V ≤ b.T

/-- Embed a four-bucket record as a five-bucket one with `S = 0`. -/
def Buckets.toBuckets5 (b : Buckets) : Buckets5 := ⟨b.C, b.I, b.R, 0, b.F, b.V, b.T⟩

/-- Five-bucket reading of the compiled core (`S` read as 0: the field no longer exists). -/
def bucketsOf5 (df : Percolator.Verify.DeploymentFacts) (c : LeanSVM.Verify.Chain) : Buckets5 :=
  (bucketsOf df c).toBuckets5

/-- With `S = 0` the old five-bucket invariant is exactly the new four-bucket one. -/
theorem inv5_iff_inv (b : Buckets) : Inv5 b.toBuckets5 ↔ Inv b := by
  unfold Inv5 Inv Buckets.toBuckets5; simp only [Nat.add_zero]

/-- **C5 (Option B)** Old-form bridge: `Spec.ChainDexConserved` gives the five-bucket `Inv5`. -/
theorem bucketsOf5_inv {df : Percolator.Verify.DeploymentFacts} {c : LeanSVM.Verify.Chain}
    (h : Percolator.Verify.Spec.ChainDexConserved df c) : Inv5 (bucketsOf5 df c) :=
  (inv5_iff_inv _).2 (bucketsOf_inv h)

/-- **C5-trace (Option B)** Old-form trace bridge, same hypotheses as `bucketsOf_inv_trace`. -/
theorem bucketsOf5_inv_trace
    (df : Percolator.Verify.DeploymentFacts) {vaultBump : UInt8}
    (tcb : Percolator.Verify.PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : LeanSVM.Verify.Pubkey → Prop}
    {c₀ cₙ : LeanSVM.Verify.Chain}
    (hAvoid : Percolator.Verify.Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hInv₀ : Percolator.Verify.Promises.ChainGlobalInv df c₀)
    (hTr : Percolator.Verify.Promises.PercolatorAgaveTrace df tcb allowedSigners
      allowedInboundPdas c₀ cₙ) :
    Inv5 (bucketsOf5 df cₙ) :=
  (inv5_iff_inv _).2 (bucketsOf_inv_trace df tcb hAvoid hInv₀ hTr)

/-- **C5 non-vacuity (Option B)** on the mainnet-key witness. -/
theorem bucketsOf5_inv_nonvacuous :
    bucketsOf5 Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain =
      ⟨100, 50, 30, 0, 20, 200, 250⟩ ∧
    Inv5 (bucketsOf5 Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain) := by
  refine ⟨?_, bucketsOf5_inv ChainBuckets.wChain_dexConserved⟩
  unfold bucketsOf5; rw [bucketsOf_inv_nonvacuous.2.1]; rfl

/-! ===========================================================================
    NON-VACUITY WITNESSES — every theorem's hypotheses hold together in a concrete world
    =========================================================================== -/

/-- Escrow PDA = 1, satellite / hook program = 2. -/
def cEx : Ctx := ⟨1, 2⟩

def resolvedFlags : Flags := ⟨false, false, false, true⟩

/-- Mint 20: account 10 (owner 5) holds the NFT, account 11 (owner 6) is empty; both canonical
    ATAs (ImmutableOwner). -/
def tokEx : Tok :=
  ⟨[10, 11], fun x => if x = 10 then 5 else 6, fun _ => true, fun x => if x = 10 then 1 else 0,
    fun _ => true⟩

/-- Portfolio 30 escrowed to `E = 1` with capital 100, receipt 50, flat, open; bound to mint 20,
    last holder 5; core buckets C = 100, R = 80, V = T = 180 (R exceeds the receipt, so the
    per-portfolio receipt is observable). -/
def wEx (f : Flags) : W :=
  { pfl := fun x => if x = 30 then some ⟨1, 100, f, 50, true, false⟩ else none,
    recs := fun x => if x = 30 then some ⟨20, 5, false⟩ else none,
    tok := fun m => if m = 20 then tokEx else Tok.empty,
    cfg := fun m => if m = 20 then some (pinned cEx) else none,
    b := ⟨100, 0, 80, 0, 180, 180⟩ }

theorem wEx_inv (f : Flags) : Inv (wEx f).b := ⟨rfl, Nat.le_refl _⟩

theorem wEx_bound (f : Flags) : Bound cEx (wEx f) := by
  refine ⟨fun p r hr => ?_, fun p pf hp _ hn => ?_⟩
  · by_cases hp : p = 30
    · subst hp
      simp only [wEx, ite_true, Option.some.injEq] at hr
      subst hr
      refine ⟨⟨_, rfl, rfl, rfl⟩, by decide, fun _ => ⟨rfl, ⟨show tokEx.accts.Nodup by decide,
        show supply tokEx ≤ 1 by decide, fun _ =>
        ⟨10, show 10 ∈ tokEx.accts by decide, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩, ?_⟩⟩
      intro p2 r2 h2 _ _
      by_cases e : p2 = 30
      · exact e
      · simp [wEx, e] at h2
    · simp [wEx, hp] at hr
  · by_cases e : p = 30
    · subst e; simp [wEx] at hn
    · simp [wEx, e] at hp

theorem wEx_holds (f : Flags) : holds (wEx f) 20 10 5 :=
  ⟨show 10 ∈ tokEx.accts by decide, rfl, rfl, rfl⟩

theorem wEx_canAct (f : Flags) : canAct cEx (wEx f) 30 5 :=
  ⟨by decide, ⟨20, 5, false⟩, _, 10, rfl, rfl, rfl, Or.inr ⟨rfl, wEx_holds f⟩⟩

theorem isSome_exists {o : Option W} (h : o.isSome = true) : ∃ w, o = some w :=
  Option.isSome_iff_exists.mp h

/-- D1 hypotheses are satisfiable (holder exits even with a resolved receipt, any flags). -/
example : ∃ w', step cEx .hookFree (wEx resolvedFlags) (.relayWithdraw 30 10 5 100) = some w' :=
  (exit_liveness_hookFree (wEx_bound _) (r := ⟨20, 5, false⟩) (pf := ⟨1, 100, resolvedFlags, 50, true, false⟩)
    rfl rfl (Or.inr ⟨rfl, wEx_holds _⟩) (by decide) (by decide)).elim fun w' h => ⟨w', h.1⟩

example : ∃ w', step cEx .hookFree (wEx Flags.clean) (.relayWithdraw 30 10 5 1) = some w' :=
  (exit_liveness_holder (wEx_bound _) (r := ⟨20, 5, false⟩) (pf := ⟨1, 100, Flags.clean, 50, true, false⟩)
    rfl rfl rfl (wEx_holds _) (by decide) (by decide)).elim fun w' h => ⟨w', h.1⟩

/-- F-3: Op 7 needs amount > 0 — the relay of 0 is refused (R4 fixed). -/
example : step cEx .hookFree (wEx Flags.clean) (.relayWithdraw 30 10 5 0) = none := by decide

/-- B8 / canAct_unique: 5 acts, 6 does not. -/
example : canAct cEx (wEx resolvedFlags) 30 5 ∧ ¬ canAct cEx (wEx resolvedFlags) 30 6 :=
  ⟨wEx_canAct _, fun h => absurd (canAct_unique (wEx_bound _) h (wEx_canAct _)) (by decide)⟩

/-- D3 / D4: with the hook in the exit path the same state is bricked for every run, while the
    hook-free two-step trace [claim; withdraw] empties the portfolio to its holder. -/
example : ∀ ops w', run cEx .hookInPath (wEx resolvedFlags) ops = some w' →
    ∃ pf', w'.pfl 30 = some pf' ∧ 100 ≤ pf'.capital := fun _ _ h =>
  (hookInPath_bricks_forever (pf := ⟨1, 100, resolvedFlags, 50, true, false⟩) rfl rfl h).elim
    fun pf' ⟨h1, _, h3⟩ => ⟨pf', h1, h3⟩

example : ((run cEx .hookFree (wEx resolvedFlags)
    [.claim 30 10 5, .relayWithdraw 30 10 5 150]).bind fun w => (w.pfl 30).map Pfl.capital)
      = some 0 := by decide

example : (step cEx .hookInPath (wEx resolvedFlags) (.relayWithdraw 30 10 5 100)).isNone = true := by
  decide

/-- R5: claim is never enabled in the hookInPath variant (here: the very state that the
    hook-free design claims from). -/
example : step cEx .hookInPath (wEx resolvedFlags) (.claim 30 10 5) = none :=
  claim_never_hookInPath 30 10 5

/-- F-6: claim moves exactly the portfolio's receipt (50), not all of R (80): R3 fixed. -/
example : ((step cEx .hookFree (wEx resolvedFlags) (.claim 30 10 5)).map
    fun w => (w.b.R, w.b.C, (w.pfl 30).map Pfl.capital, (w.pfl 30).map Pfl.receipt)) =
      some (30, 150, some 150, some 0) := by decide

example : ∃ w', step cEx .hookFree (wEx resolvedFlags) (.claim 30 10 5) = some w' :=
  isSome_exists (by decide)

/-- B2 / B3 / B4: a clean transfer 10 → 11 succeeds and moves the NFT to owner 6. -/
example : (step cEx .hookFree (wEx Flags.clean) (.transfer 30 20 10 11)).isSome = true := by decide

example : ((step cEx .hookFree (wEx Flags.clean) (.transfer 30 20 10 11)).map
    fun w => ((w.tok 20).bal 10, (w.tok 20).bal 11, (w.recs 30).map Rec.lastHolder)) =
      some (0, 1, some 6) := by decide

/-- B5: the same transfer with a resolved receipt is refused by the hook (atomic revert). -/
example : step cEx .hookFree (wEx resolvedFlags) (.transfer 30 20 10 11) = none :=
  transfer_atomic_on_gate (pf := ⟨1, 100, resolvedFlags, 50, true, false⟩) rfl rfl

/-- B5' (M12): sending into a fresh NON-immutable account 12 is refused by the hook, while a
    fresh immutable one works. -/
example : (run cEx .hookFree (wEx Flags.clean) [.openAcct 20 12 6 false, .transfer 30 20 10 12])
    = none := by decide
example : (run cEx .hookFree (wEx Flags.clean)
    [.openAcct 20 12 6 true, .transfer 30 20 10 12]).isSome = true := by decide

/-- B6: a spoofed direct `Execute` passes validation but changes nothing (lastHolder stays 5). -/
example : ((step cEx .hookFree (wEx Flags.clean) (.spoofExec 30 20)).map
    fun w => (w.recs 30).map Rec.lastHolder) = some (some 5) := by decide

/-- D6'' (M12): the owner of the holding ATA cannot be changed (immutable) … -/
example : step cEx .hookFree (wEx Flags.clean) (.setOwner 20 10 7 5) = none := by decide

/-- … the hypotheses of `setOwner_keeps_holder` are satisfiable (owner change of a fresh,
    non-immutable, EMPTY account succeeds) … -/
example : ∃ w', step cEx .hookFree
    ({ wEx Flags.clean with tok := fun m => if m = 20 then openTok tokEx 12 6 false else Tok.empty })
    (.setOwner 20 12 7 6) = some w' := isSome_exists (by decide)

/-- … and the immutability conjunct of `TokOk` is load-bearing: in a V2.2-like ledger whose
    holding account lacks ImmutableOwner, `SetAuthority` moves control of the NFT to 7 with no
    hook, while `lastHolder` stays 5 (the M12 bypass the port closes). -/
example : ((step cEx .hookFree
    ({ wEx Flags.clean with tok := fun m => if m = 20 then { tokEx with immut := fun _ => false }
                                            else Tok.empty })
    (.setOwner 20 10 7 5)).map fun w => ((w.tok 20).owner 10, (w.recs 30).map Rec.lastHolder)) =
      some (7, some 5) := by decide

/-- D5 second branch (F-1, R1 fixed): a direct Token-2022 burn (no hook) then the permissionless
    reconcile rebinds control to lastHolder 5, who then claims the pending receipt and withdraws
    everything; a stranger (6) can do neither. -/
example : ((run cEx .hookFree (wEx resolvedFlags)
    [.directBurn 20 10 5, .reconcile 30, .claim 30 0 5, .relayWithdraw 30 0 5 150]).bind
      fun w => (w.pfl 30).map Pfl.capital) = some 0 := by decide
example : (run cEx .hookFree (wEx resolvedFlags)
    [.directBurn 20 10 5, .reconcile 30, .claim 30 0 6]).isSome = false := by decide
/-- Reconcile pays nothing and works on a NON-flat (open) position too. -/
example : ((run cEx .hookFree (wEx Flags.clean)
    [.coreEvent 30 Flags.clean 0 false, .directBurn 20 10 5, .reconcile 30]).map
      fun w => (w.b, (w.pfl 30).map Pfl.capital, (w.recs 30).map Rec.recovered)) =
      some (⟨100, 0, 80, 0, 180, 180⟩, some 100, some true) := by decide

/-- After reconcile, a look-alike mint re-created at the closed address 20 by the adversary
    (owner 9) authorizes nothing: 9 cannot withdraw, 5 still can. -/
example : (run cEx .hookFree (wEx Flags.clean)
    [.directBurn 20 10 5, .reconcile 30, .advMint 20 13 9, .relayWithdraw 30 13 9 1]).isSome
      = false := by decide
example : (run cEx .hookFree (wEx Flags.clean)
    [.directBurn 20 10 5, .reconcile 30, .advMint 20 13 9, .relayWithdraw 30 13 5 1]).isSome
      = true := by decide

/-- Hypotheses of `reconciled_only_lastHolder` / `after_reconcile_rebound` / D5 reconcile branch
    are satisfiable. -/
example : ∃ w1 w', step cEx .hookFree (wEx Flags.clean) (.directBurn 20 10 5) = some w1 ∧
    step cEx .hookFree w1 (.reconcile 30) = some w' := by
  obtain ⟨w1, h1⟩ := isSome_exists
    (o := step cEx .hookFree (wEx Flags.clean) (.directBurn 20 10 5)) (by decide)
  obtain ⟨w', h2⟩ := isSome_exists (o := step cEx .hookFree w1 (.reconcile 30)) (by
    have : (run cEx .hookFree (wEx Flags.clean) [.directBurn 20 10 5, .reconcile 30]).isSome
        = true := by decide
    simp only [run, h1] at this
    revert this; cases step cEx .hookFree w1 (.reconcile 30) <;> simp)
  exact ⟨w1, w', h1, h2⟩

/-- R2 fixed: an empty, receipt-free portfolio is burned, which CLOSES it; a later deposit is
    refused (no orphan sink). Hypotheses of `after_burn_closed` / `burned_authorizes_nothing`
    are satisfiable. -/
def wZero : W :=
  { wEx Flags.clean with
    pfl := fun x => if x = 30 then some ⟨1, 0, Flags.clean, 0, true, false⟩ else none,
    b := ⟨0, 0, 80, 0, 80, 80⟩ }

example : ∃ w', step cEx .hookFree wZero (.burn 30 10 5) = some w' := isSome_exists (by decide)
example : (run cEx .hookFree wZero [.burn 30 10 5, .deposit 30 77]) = none := by decide
example : ((step cEx .hookFree wZero (.burn 30 10 5)).map fun w => (w.pfl 30).map Pfl.closed) =
    some (some true) := by decide
/-- Burn is refused while a receipt is pending (no receipt can be burned away). -/
example : step cEx .hookFree
    { wZero with pfl := fun x => if x = 30 then some ⟨1, 0, resolvedFlags, 50, true, false⟩ else none }
    (.burn 30 10 5) = none := by decide

/-- D5 / D5b hypotheses are satisfiable (holder branch at `wEx`; the reconcile branch is
    exercised by the concrete traces above). -/
example := no_stranding (wEx_bound Flags.clean) (p := 30) (r := ⟨20, 5, false⟩)
  (pf := ⟨1, 100, Flags.clean, 50, true, false⟩) rfl rfl
example := no_unreachable (wEx_bound Flags.clean) (p := 30)
  (pf := ⟨1, 100, Flags.clean, 50, true, false⟩) rfl rfl
example : Live cEx (wEx resolvedFlags) 30 5 := canAct_live (wEx_bound _) (wEx_canAct _)

/-- F3+: the hypotheses of `relay_requires_canAct` / `relay_only_by_controller` hold. -/
example : canAct cEx (wEx Flags.clean) 30 5 ∧ ∀ s', canAct cEx (wEx Flags.clean) 30 s' → s' = 5 := by
  obtain ⟨w', h⟩ := isSome_exists
    (o := step cEx .hookFree (wEx Flags.clean) (.relayWithdraw 30 10 5 10)) (by decide)
  exact relay_only_by_controller (wEx_bound _) (Or.inl h)

/-- E2: a fresh portfolio can be minted; the existing one never again. -/
example : (step cEx .hookFree (wEx Flags.clean) (.mint 31 21 12 7)).isSome = true := by decide
example : step cEx .hookFree (wEx Flags.clean) (.mint 30 21 12 7) = none :=
  portfolio_bound_at_most_once (ops := []) (by simp [wEx]) rfl 21 12 7

/-- E3: the live mint 20 cannot be re-created or minted into. -/
example : step cEx .hookFree (wEx Flags.clean) (.advMint 20 12 7) = none :=
  (live_mint_not_remintable (wEx_bound _) (r := ⟨20, 5, false⟩) (p := 30) rfl rfl 12 7).1

/-- **D4** The brick is real and the hook-free design avoids it: a concrete escrowed world
    satisfying `Bound` and `Inv`, whose holder has a resolved payout, is frozen forever when the
    verbatim gate sits in the exit path, but is emptied to its holder by the hook-free trace. -/
theorem brick_is_real : ∃ (c : Ctx) (w : W) (p a s : Key) (pf : Pfl),
    Bound c w ∧ Inv w.b ∧ w.pfl p = some pf ∧ 0 < pf.capital ∧ canAct c w p s ∧
    (∀ ops w', run c .hookInPath w ops = some w' →
      ∃ pf', w'.pfl p = some pf' ∧ pf.capital ≤ pf'.capital) ∧
    ∃ w', run c .hookFree w [.claim p a s, .relayWithdraw p a s 150] = some w' ∧
      (w'.pfl p).map Pfl.capital = some 0 := by
  refine ⟨cEx, wEx resolvedFlags, 30, 10, 5, ⟨1, 100, resolvedFlags, 50, true, false⟩,
    wEx_bound _, wEx_inv _, rfl, by decide, wEx_canAct _, fun _ _ h => ?_, ?_⟩
  · obtain ⟨pf', h1, _, h3⟩ :=
      hookInPath_bricks_forever (p := 30) (pf := ⟨1, 100, resolvedFlags, 50, true, false⟩) rfl rfl h
    exact ⟨pf', h1, h3⟩
  · cases hrun : run cEx .hookFree (wEx resolvedFlags)
        [.claim 30 10 5, .relayWithdraw 30 10 5 150] with
    | none => exact absurd hrun (by decide)
    | some w' =>
      refine ⟨w', rfl, ?_⟩
      have := (show ((run cEx .hookFree (wEx resolvedFlags)
        [.claim 30 10 5, .relayWithdraw 30 10 5 150]).bind fun w => (w.pfl 30).map Pfl.capital)
          = some 0 by decide)
      rw [hrun] at this; exact this

/-- F3: two non-holders (7, 8) are indistinguishable for every signer-gated op. -/
example : ∀ m', holds (wEx Flags.clean) m' 10 7 ↔ holds (wEx Flags.clean) m' 10 8 := by
  intro m'
  by_cases e : m' = 20
  · subst e; simp [holds, wEx, tokEx]
  · simp [holds, wEx, e, Tok.empty]

/-- F2: the PDA can sign nothing (e.g. it cannot withdraw from its own escrow). -/
example : step cEx .hookFree (wEx Flags.clean) (.relayWithdraw 30 10 1 10) = none :=
  (escrow_unsignable (c := cEx) 30 20 10 0 10).2.2.1

/-! ---------------------------------------------------------------------------
    Gemini review fixes (4 Dec 2026) — non-vacuity witnesses
    --------------------------------------------------------------------------- -/

theorem wZero_bound : Bound cEx wZero := by
  refine ⟨fun p r hr => ?_, fun p pf hp _ hn => ?_⟩
  · by_cases hp : p = 30
    · subst hp
      simp only [wZero, wEx, ite_true, Option.some.injEq] at hr
      subst hr
      refine ⟨⟨_, rfl, rfl, rfl⟩, by decide, fun _ => ⟨rfl, ⟨show tokEx.accts.Nodup by decide,
        show supply tokEx ≤ 1 by decide, fun _ =>
        ⟨10, show 10 ∈ tokEx.accts by decide, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩, ?_⟩⟩
      intro p2 r2 h2 _ _
      by_cases e : p2 = 30
      · exact e
      · simp [wZero, wEx, e] at h2
    · simp [wZero, wEx, hp] at hr
  · by_cases e : p = 30
    · subst e; simp [wZero, wEx] at hn
    · simp [wZero, wEx, e] at hp

/-- P0-1 fixed: Gemini's trace (make the empty portfolio NON-flat, then burn) is now refused,
    exactly as compiled CloseAccount refuses (`PErr.nonzeroState`) … -/
example : run cEx .hookFree wZero [.coreEvent 30 Flags.clean 0 false, .burn 30 10 5] = none := by
  decide
/-- … and once flat again the burn goes through (the new `flat` guard is not over-restrictive). -/
example : (run cEx .hookFree wZero
    [.coreEvent 30 Flags.clean 0 false, .coreEvent 30 Flags.clean 0 true, .burn 30 10 5]).isSome
      = true := by decide
/-- `Live`'s (now flat-guarded) burn clause is non-vacuous: its antecedents hold at `wZero`. -/
example : canAct cEx wZero 30 5 ∧ Live cEx wZero 30 5 := by
  have hc : canAct cEx wZero 30 5 :=
    ⟨by decide, ⟨20, 5, false⟩, _, 10, rfl, rfl, rfl,
      Or.inr ⟨rfl, ⟨show 10 ∈ tokEx.accts by decide, rfl, rfl, rfl⟩⟩⟩
  exact ⟨hc, canAct_live wZero_bound hc⟩

/-- D5b closed-orphan branch (P2-4): after a satellite burn, `no_unreachable` lands in its SECOND
    disjunct — closed, empty, flat, receipt-free, record-less, frozen for every run. -/
example : ∃ w2 pf, step cEx .hookFree wZero (.burn 30 10 5) = some w2 ∧ w2.pfl 30 = some pf ∧
    w2.recs 30 = none ∧ pf.closed = true ∧ pf.flat = true ∧
    ∀ md ops w3, run cEx md w2 ops = some w3 → w3.pfl 30 = some pf := by
  obtain ⟨w2, h2⟩ := isSome_exists (o := step cEx .hookFree wZero (.burn 30 10 5)) (by decide)
  have hB2 := bound_preserved wZero_bound h2
  obtain ⟨_, pf0, _, _, ⟨_, ho0, _⟩, hw⟩ := burn_spec h2
  have hp : w2.pfl 30 = some { pf0 with closed := true } := by rw [hw]; simp
  have hrn : w2.recs 30 = none := by rw [hw]; simp
  rcases no_unreachable hB2 hp ho0 with ⟨r, hr, _⟩ | ⟨_, hcl, _, _, hfl, hfr⟩
  · rw [hrn] at hr; cases hr
  · exact ⟨w2, _, h2, hp, hrn, hcl, hfl, hfr⟩

/-- P2-4: compiled Op 6 needs `amount > 0`; a 0 deposit is refused. -/
example : step cEx .hookFree (wEx Flags.clean) (.deposit 30 0) = none := by decide
example : (step cEx .hookFree (wEx Flags.clean) (.deposit 30 1)).isSome = true := by decide
/-- P2-4: burn now also obeys the hook-in-exit-path gate (refused under a liquidation lock in
    `hookInPath`, accepted hook-free). -/
example : step cEx .hookInPath
    { wZero with pfl := fun x => if x = 30 then some ⟨1, 0, ⟨true, false, false, false⟩, 0, true, false⟩
                                 else none } (.burn 30 10 5) = none := by decide
example : (step cEx .hookFree
    { wZero with pfl := fun x => if x = 30 then some ⟨1, 0, ⟨true, false, false, false⟩, 0, true, false⟩
                                 else none } (.burn 30 10 5)).isSome = true := by decide

/-- P0-2: core Op 17 is permissionless — no signer at all — and credits exactly the portfolio's
    own receipt (50 of R = 80) into its own capital. -/
example : ((step cEx .hookFree (wEx resolvedFlags) (.coreClaim 30)).map
    fun w => (w.b.R, w.b.C, (w.pfl 30).map Pfl.capital, (w.recs 30).map Rec.lastHolder)) =
      some (30, 150, some 150, some 5) := by decide
example : ∃ w', step cEx .hookFree (wEx resolvedFlags) (.coreClaim 30) = some w' :=
  isSome_exists (by decide)
/-- P0-2: `sweepResolvedDust` writes `I` (so `writesI = false` in C4 is load-bearing): dust to
    `I` when shares exist, then (no shares) the orphan `I` moves to `F`; `Inv` holds throughout. -/
example : ((run cEx .hookFree (wEx Flags.clean) [.sweep 10 true 0]).map fun w => (w.b.I, w.b.R))
    = some (10, 70) := by decide
example : ((run cEx .hookFree (wEx Flags.clean) [.sweep 10 true 0, .sweep 5 false 10]).map
    fun w => (w.b.I, w.b.R, w.b.F)) = some (0, 65, 15) := by decide
example : ∃ w', step cEx .hookFree (wEx Flags.clean) (.sweep 10 true 0) = some w' ∧
    Inv w'.b ∧ w'.b.I = 10 := by
  obtain ⟨w', h⟩ := isSome_exists (o := step cEx .hookFree (wEx Flags.clean) (.sweep 10 true 0))
    (by decide)
  exact ⟨w', h, (step_conservation (wEx_inv _) h).1, by
    rw [(sweep_insurance h).2.2.1 rfl |>.1]; rfl⟩
/-- the orphan branch of `sweep_insurance` is reachable (orphan 10 ≤ I = 10). -/
example : (step cEx .hookFree
    { wEx Flags.clean with b := ⟨100, 10, 70, 0, 180, 180⟩ } (.sweep 5 false 10)).isSome = true := by
  decide
/-- C4 (satellite) hypotheses are satisfiable: a relayed withdraw keeps `I`. -/
example : ∃ w', step cEx .hookFree (wEx Flags.clean) (.relayWithdraw 30 10 5 1) = some w' ∧
    w'.b.I = (wEx Flags.clean).b.I := by
  obtain ⟨w', h⟩ := isSome_exists
    (o := step cEx .hookFree (wEx Flags.clean) (.relayWithdraw 30 10 5 1)) (by decide)
  exact ⟨w', h, sat_ops_keep_I rfl (wEx_inv _) h⟩
/-- C6' hypotheses satisfiable through the theorem. -/
example : ∃ w', step cEx .hookFree (wEx resolvedFlags) (.coreClaim 30) = some w' ∧
    ∀ q, q ≠ 30 → w'.pfl q = (wEx resolvedFlags).pfl q := by
  obtain ⟨w', h⟩ := isSome_exists
    (o := step cEx .hookFree (wEx resolvedFlags) (.coreClaim 30)) (by decide)
  obtain ⟨_, _, _, _, _, _, _, hq⟩ := coreClaim_moves_own_receipt h
  exact ⟨w', h, hq⟩
/-- D3 still holds with direct Op 17 in the op set (the hookInPath variant gates it too). -/
example : step cEx .hookInPath (wEx resolvedFlags) (.coreClaim 30) = none := by decide

/-- P2-1: the controller is never the zero key. -/
example : (5 : Key) ≠ 0 := canAct_ne_zero (wEx_bound _) (wEx_canAct Flags.clean)

/-- P1-2: an OPEN position (non-flat, funded, not resolved) — `Live` is vacuous there … -/
def wOpen : W :=
  { wEx Flags.clean with
    pfl := upd (wEx Flags.clean).pfl 30
      (some { (⟨1, 100, Flags.clean, 50, true, false⟩ : Pfl) with
        flags := { Flags.clean with resolved := Flags.clean.resolved || Flags.clean.resolved },
        receipt := if Flags.clean.resolved = false ∧ Flags.clean.resolved = true then 0 else 50,
        flat := false }) }

theorem wOpen_step :
    step cEx .hookFree (wEx Flags.clean) (.coreEvent 30 Flags.clean 0 false) = some wOpen := rfl
theorem wOpen_bound : Bound cEx wOpen := bound_preserved (wEx_bound _) wOpen_step
theorem wOpen_canAct : canAct cEx wOpen 30 5 := coreEvent_keeps_canAct wOpen_step (wEx_canAct _)

example : ((wOpen.pfl 30).map fun pf => (pf.flat, pf.capital, pf.flags.resolved)) =
    some (false, 100, false) := by decide
example : ∀ amt, ¬ coreOk wOpen.b ⟨1, 100, Flags.clean, 50, false, false⟩ amt :=
  fun _ => coreOk_needs_flat rfl
/-- … and the moment the core flattens it, the same controller 5 is `Live` with an effective
    withdraw clause (hypotheses of `live_after_flatten` satisfiable). -/
example : ∃ w2 pf', step cEx .hookFree wOpen (.coreEvent 30 Flags.clean 0 true) = some w2 ∧
    w2.pfl 30 = some pf' ∧ pf'.flat = true ∧ Live cEx w2 30 5 := by
  obtain ⟨w2, h2⟩ :=
    isSome_exists (o := step cEx .hookFree wOpen (.coreEvent 30 Flags.clean 0 true)) (by decide)
  obtain ⟨pf', hp, hf, _, hl, _⟩ := live_after_flatten wOpen_bound wOpen_canAct h2
  exact ⟨w2, pf', h2, hp, hf, hl⟩
example : ((run cEx .hookFree wOpen
    [.coreEvent 30 Flags.clean 0 true, .relayWithdraw 30 10 5 100]).bind
      fun w => (w.pfl 30).map Pfl.capital) = some 0 := by decide

/-- P1-4: the pinned config has NO hook / metadata-pointer authority. -/
example : (pinned cEx).hookAuth = none ∧ (pinned cEx).metaAuth = none ∧
    (pinned cEx).closeAuth = cEx.E ∧ (pinned cEx).freezeAuth = cEx.E ∧
    (pinned cEx).mintAuth = none := by decide
example : (wEx Flags.clean).cfg 20 = some ⟨2, none, none, 1, 1, none⟩ :=
  cfg_pinned_while_live (wEx_bound _) (p := 30) (r := ⟨20, 5, false⟩) rfl rfl

end Percolator.NftMath
