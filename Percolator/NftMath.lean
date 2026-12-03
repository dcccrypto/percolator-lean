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
  Statements: `~/v22-lean-1203/port-notes/STATEMENTS-M5-nft.md` (Parts A–G).

  SPEC DEPARTURE
  * What departs. Toly's core has no transferable position token and no external program in any
    exit path: `Portfolio.owner` is written only by `InitPortfolio` and every exit is a core op
    signed by that owner. V2.2 adds (1) a Token-2022 NFT whose holder controls an escrowed
    portfolio, (2) a transfer-hook program that gates NFT transfers, (3) an escrow owner (the NFT
    program's `mint_authority` PDA) so that the NFT program sits between the holder and the core.
  * Port design forced by the Lean core (no owner-rewrite op): the satellite creates the portfolio
    already owned by the escrow PDA `E` and RELAYS owner-gated core ops (Op 7 withdraw, Op 17 claim)
    after checking the holder proof. The satellite is in the exit path; the Token-2022 hook is NOT
    (it is only in the transfer path). V2.2 can hand a live position back unwrapped (tag 82); the
    port cannot, so port Burn needs an empty portfolio and exit is relay-withdraw.
  * Spec-compliant alternative (documented, not adopted): an NFT that only MIRRORS ownership
    (no escrow, no relay); withdraw is the plain core Op 7 by the owner and never touches the NFT
    program or its hook.
  * The hook-in-exit-path variant (`Mode.hookInPath`) is modelled and proved UNSAFE
    (`hookInPath_bricks_forever`); the V2.2 / port design (`Mode.hookFree`) is proved live
    (`exit_liveness_hookFree`, `no_stranding`).
  * Port hardening vs V2.2 (strengthening, logged): the hook also refuses a destination token
    account owned by the escrow PDA `E` (V2.2 only refuses the zero pubkey); without it a holder
    can send the NFT to an account nobody can ever sign for and brick the position.

  TIES TO THE CORE. Abstract five-bucket record `Buckets`; `bucketsOf_inv` maps the compiled
  `UserSecurity.WorldInv` to `Inv`. Conservation is Toly's form `C + I + R + S + F = V ∧ V ≤ T`.
  `coreOk` is the abstract stand-in for compiled Op 7 enabledness (Thm 4a supplies it for flat
  portfolios); refinement to a compiled satellite is a later stage.

  STRICTLY PURE KERNEL: `[propext, Classical.choice, Quot.sound]` only. No sorry, no axiom,
  no native_decide, no bv_decide, no maxHeartbeats.
-/
import Percolator.UserSecurityWorld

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

/-! ===========================================================================
    PART B (ledger) — Token-2022 token accounts of one mint
    =========================================================================== -/

/-- Point update of a function. -/
def upd {β : Type} (f : Key → β) (k : Key) (v : β) : Key → β := fun x => if x = k then v else f x

@[simp] theorem upd_same {β : Type} (f : Key → β) (k : Key) (v : β) : upd f k v k = v := by
  simp [upd]

theorem upd_ne {β : Type} (f : Key → β) {k x : Key} (v : β) (h : x ≠ k) : upd f k v x = f x := by
  simp [upd, h]

/-- The token accounts of one mint: addresses, owner wallet, initialized flag, balance. -/
structure Tok where
  accts : List Key
  owner : Key → Key
  init  : Key → Bool
  bal   : Key → Nat

/-- Total supply of the mint = sum of balances over its token accounts. -/
def supply (t : Tok) : Nat := (t.accts.map t.bal).sum

/-- No token accounts (a closed or never-created mint). -/
def Tok.empty : Tok := ⟨[], fun _ => 0, fun _ => false, fun _ => 0⟩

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
  ⟨⟨[10, 11], fun _ => 5, fun _ => true, fun x => if x = 10 then 1 else 0⟩, by decide⟩

/-! ===========================================================================
    PART B (world) — escrowed portfolios, NFT records, mint configs, core buckets
    =========================================================================== -/

/-- Abstract transfer-gate flags (V2.2 `leg_transfer_gate` / B-3 guardrail 3:
    liquidation lock, stale, close in progress, resolved payout receipt present). -/
structure Flags where
  liqLock  : Bool
  stale    : Bool
  closing  : Bool
  resolved : Bool
deriving DecidableEq, Repr

/-- The hook's transfer gate: transferable iff no flag is set. -/
def gate (f : Flags) : Bool := !f.liqLock && !f.stale && !f.closing && !f.resolved

def Flags.clean : Flags := ⟨false, false, false, false⟩

/-- A core portfolio, abstracted to owner, free capital and gate flags. -/
structure Pfl where
  owner   : Key
  capital : Nat
  flags   : Flags
deriving DecidableEq, Repr

/-- The satellite's PositionNft record for one portfolio. -/
structure Rec where
  mint       : Key
  lastHolder : Key
deriving DecidableEq, Repr

/-- Token-2022 mint authorities relevant here (TransferHook program + authority, close
    authority, mint authority). -/
structure Cfg where
  hookProg  : Key
  hookAuth  : Key
  closeAuth : Key
  mintAuth  : Option Key
deriving DecidableEq, Repr

/-- Core five buckets plus `T` = actual SPL vault balance. -/
structure Buckets where
  C : Nat
  I : Nat
  R : Nat
  S : Nat
  F : Nat
  V : Nat
  T : Nat
deriving DecidableEq, Repr

/-- Toly's conservation form: `C + I + R + S + F = V ∧ V ≤ T_actual`. -/
def Inv (b : Buckets) : Prop := b.C + b.I + b.R + b.S + b.F = b.V ∧ b.V ≤ b.T

/-- Deployment constants: the escrow PDA `E` (`["mint_authority"]` of the satellite) and the
    satellite / hook program id `SAT`. -/
structure Ctx where
  E   : Key
  SAT : Key

/-- Mint config written at MintPositionNft: hook = satellite, every authority = the PDA,
    mint authority burned (`set_mint_authority_none`). -/
def pinned (c : Ctx) : Cfg := ⟨c.SAT, c.E, c.E, none⟩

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

/-- Abstract compiled Op 7 enabledness for amount `amt` (Thm 4a discharges it on flat portfolios). -/
def coreOk (b : Buckets) (pf : Pfl) (amt : Nat) : Prop :=
  amt ≤ pf.capital ∧ amt ≤ b.C ∧ amt ≤ b.V ∧ amt ≤ b.T

instance (b : Buckets) (pf : Pfl) (amt : Nat) : Decidable (coreOk b pf amt) := by
  unfold coreOk; infer_instance

/-- A fresh 1-of-1 mint: one account `a` owned by `s` holding the unit. -/
def mintTok (s a : Key) : Tok := ⟨[a], fun _ => s, fun _ => true, fun x => if x = a then 1 else 0⟩

/-- `s` can act on portfolio `p` (holder path; the owner path needs signer = `E`, impossible). -/
def canAct (c : Ctx) (w : W) (p s : Key) : Prop :=
  s ≠ c.E ∧ ∃ r pf a, w.recs p = some r ∧ w.pfl p = some pf ∧ pf.owner = c.E ∧ holds w r.mint a s

/-- Add a fresh (balance 0, initialized) token account `a` owned by `o`. -/
def openTok (t : Tok) (a o : Key) : Tok :=
  ⟨a :: t.accts, upd t.owner a o, upd t.init a true, upd t.bal a 0⟩

inductive Op where
  /-- Satellite MintPositionNft (port: creates portfolio `p` owned by `E`, mint `m`, ATA `a`). -/
  | mint (p m a s : Key)
  /-- Create token account `a` of mint `m` for owner `o` (ATA program; permissionless). -/
  | openAcct (m a o : Key)
  /-- Token-2022 TransferChecked of a pinned NFT; runs the hook (gate + last_holder record). -/
  | transfer (p m src dst : Key)
  /-- Token-2022 transfer of a NON-pinned mint (no hook of ours). -/
  | plainTransfer (m src dst : Key)
  /-- Direct `Execute` call with no transfer in flight: validates, records nothing. -/
  | spoofExec (p m : Key)
  /-- Token-2022 Burn by the account owner — does NOT invoke the hook. -/
  | directBurn (m a s : Key)
  /-- Satellite Burn (holder, empty portfolio): closes record + mint. -/
  | burn (p a s : Key)
  /-- Permissionless ReconcileBurnedNft: supply 0 → pay all capital to `lastHolder`. -/
  | reconcile (p : Key)
  /-- Satellite relay of core Op 7 for the holder (pays the holder). -/
  | relayWithdraw (p a s amt : Nat)
  /-- Satellite relay of core Op 17 for the holder (R → C, clears the resolved receipt). -/
  | claim (p a s x : Nat)
  /-- Core Op 6 (permissionless deposit). -/
  | deposit (p amt : Nat)
  /-- Permissionless keeper progress: clears lock / stale / closing (never `resolved`). -/
  | crank (p : Key)
  /-- Adversarial core event: sets lock / stale / closing arbitrarily, may SET `resolved`. -/
  | coreEvent (p : Key) (f : Flags)
  /-- Unsolicited SPL donation to the core vault. -/
  | donate (d : Nat)
  /-- Adversary creates its own mint at a closed/unused address with its own authorities. -/
  | advMint (m a s : Key)
  /-- Mint-authority MintTo (only possible if the mint still has a mint authority). -/
  | advMintTo (m a : Key)

def step (c : Ctx) (md : Mode) (w : W) : Op → Option W
  | .mint p m a s =>
    if s ≠ c.E ∧ s ≠ 0 ∧ w.pfl p = none ∧ w.recs p = none ∧ w.cfg m = none then
      some { w with pfl := upd w.pfl p (some ⟨c.E, 0, Flags.clean⟩),
                    recs := upd w.recs p (some ⟨m, s⟩),
                    tok := upd w.tok m (mintTok s a),
                    cfg := upd w.cfg m (some (pinned c)) }
    else none
  | .openAcct m a o =>
    if w.cfg m ≠ none ∧ a ∉ (w.tok m).accts then
      some { w with tok := upd w.tok m (openTok (w.tok m) a o) }
    else none
  | .transfer p m src dst =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if w.cfg m = some (pinned c) ∧ r.mint = m ∧ gate pf.flags = true ∧
          src ∈ (w.tok m).accts ∧ dst ∈ (w.tok m).accts ∧ src ≠ dst ∧
          (w.tok m).init src = true ∧ (w.tok m).init dst = true ∧ (w.tok m).bal src = 1 ∧
          (w.tok m).owner src ≠ c.E ∧ (w.tok m).owner dst ≠ 0 ∧ (w.tok m).owner dst ≠ c.E then
        some { w with
          tok := upd w.tok m { (w.tok m) with
            bal := upd (upd (w.tok m).bal src 0) dst ((w.tok m).bal dst + 1) },
          recs := upd w.recs p (some { r with lastHolder := (w.tok m).owner dst }) }
      else none
    | _, _ => none
  | .plainTransfer m src dst =>
    if w.cfg m ≠ none ∧ w.cfg m ≠ some (pinned c) ∧ src ∈ (w.tok m).accts ∧
        dst ∈ (w.tok m).accts ∧ src ≠ dst ∧ 1 ≤ (w.tok m).bal src then
      some { w with tok := upd w.tok m { (w.tok m) with
        bal := upd (upd (w.tok m).bal src ((w.tok m).bal src - 1)) dst ((w.tok m).bal dst + 1) } }
    else none
  | .spoofExec p m =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if w.cfg m = some (pinned c) ∧ r.mint = m ∧ gate pf.flags = true then some w else none
    | _, _ => none
  | .directBurn m a s =>
    if a ∈ (w.tok m).accts ∧ (w.tok m).owner a = s ∧ s ≠ c.E ∧ 1 ≤ (w.tok m).bal a then
      some { w with tok := upd w.tok m { (w.tok m) with
        bal := upd (w.tok m).bal a ((w.tok m).bal a - 1) } }
    else none
  | .burn p a s =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if s ≠ c.E ∧ pf.owner = c.E ∧ holds w r.mint a s ∧ pf.capital = 0 then
        some { w with recs := upd w.recs p none, tok := upd w.tok r.mint Tok.empty,
                      cfg := upd w.cfg r.mint none }
      else none
    | _, _ => none
  | .reconcile p =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if supply (w.tok r.mint) = 0 ∧ coreOk w.b pf pf.capital ∧ modeOk md pf.flags then
        some { w with pfl := upd w.pfl p (some { pf with capital := 0 }),
                      recs := upd w.recs p none, tok := upd w.tok r.mint Tok.empty,
                      cfg := upd w.cfg r.mint none,
                      b := { w.b with C := w.b.C - pf.capital, V := w.b.V - pf.capital,
                                      T := w.b.T - pf.capital } }
      else none
    | _, _ => none
  | .relayWithdraw p a s amt =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if s ≠ c.E ∧ pf.owner = c.E ∧ holds w r.mint a s ∧ coreOk w.b pf amt ∧
          modeOk md pf.flags then
        some { w with pfl := upd w.pfl p (some { pf with capital := pf.capital - amt }),
                      b := { w.b with C := w.b.C - amt, V := w.b.V - amt, T := w.b.T - amt } }
      else none
    | _, _ => none
  | .claim p a s x =>
    match w.recs p, w.pfl p with
    | some r, some pf =>
      if s ≠ c.E ∧ pf.owner = c.E ∧ holds w r.mint a s ∧ pf.flags.resolved = true ∧
          x ≤ w.b.R ∧ modeOk md pf.flags then
        some { w with
          pfl := upd w.pfl p (some { pf with capital := pf.capital + x,
                                             flags := { pf.flags with resolved := false } }),
          b := { w.b with R := w.b.R - x, C := w.b.C + x } }
      else none
    | _, _ => none
  | .deposit p amt =>
    match w.pfl p with
    | some pf =>
      some { w with pfl := upd w.pfl p (some { pf with capital := pf.capital + amt }),
                    b := { w.b with C := w.b.C + amt, V := w.b.V + amt, T := w.b.T + amt } }
    | none => none
  | .crank p =>
    match w.pfl p with
    | some pf =>
      some { w with pfl := upd w.pfl p (some { pf with
        flags := { pf.flags with liqLock := false, stale := false, closing := false } }) }
    | none => none
  | .coreEvent p f =>
    match w.pfl p with
    | some pf =>
      some { w with pfl := upd w.pfl p (some { pf with
        flags := { f with resolved := pf.flags.resolved || f.resolved } }) }
    | none => none
  | .donate d => some { w with b := { w.b with T := w.b.T + d } }
  | .advMint m a s =>
    if w.cfg m = none ∧ s ≠ c.E then
      some { w with tok := upd w.tok m (mintTok s a), cfg := upd w.cfg m (some ⟨s, s, s, some s⟩) }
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
    s ≠ c.E ∧ s ≠ 0 ∧ w.pfl p = none ∧ w.recs p = none ∧ w.cfg m = none ∧
    w' = { w with pfl := upd w.pfl p (some ⟨c.E, 0, Flags.clean⟩),
                  recs := upd w.recs p (some ⟨m, s⟩),
                  tok := upd w.tok m (mintTok s a),
                  cfg := upd w.cfg m (some (pinned c)) } := by
  simp only [step] at h
  split at h
  · rename_i hg
    obtain ⟨g1, g2, g3, g4, g5⟩ := hg
    exact ⟨g1, g2, g3, g4, g5, (Option.some.inj h).symm⟩
  · cases h

theorem openAcct_spec {m a o : Key} (h : step c md w (.openAcct m a o) = some w') :
    w.cfg m ≠ none ∧ a ∉ (w.tok m).accts ∧
    w' = { w with tok := upd w.tok m (openTok (w.tok m) a o) } := by
  simp only [step] at h
  split at h
  · rename_i hg
    exact ⟨hg.1, hg.2, (Option.some.inj h).symm⟩
  · cases h

theorem transfer_spec {p m src dst : Key} (h : step c md w (.transfer p m src dst) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      w.cfg m = some (pinned c) ∧ r.mint = m ∧ gate pf.flags = true ∧
      src ∈ (w.tok m).accts ∧ dst ∈ (w.tok m).accts ∧ src ≠ dst ∧
      (w.tok m).init src = true ∧ (w.tok m).init dst = true ∧ (w.tok m).bal src = 1 ∧
      (w.tok m).owner src ≠ c.E ∧ (w.tok m).owner dst ≠ 0 ∧ (w.tok m).owner dst ≠ c.E ∧
      w' = { w with
          tok := upd w.tok m { (w.tok m) with
            bal := upd (upd (w.tok m).bal src 0) dst ((w.tok m).bal dst + 1) },
          recs := upd w.recs p (some { r with lastHolder := (w.tok m).owner dst }) } := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hg
      exact ⟨r, pf, hr, hp, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
        (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem plainTransfer_spec {m src dst : Key} (h : step c md w (.plainTransfer m src dst) = some w') :
    w.cfg m ≠ none ∧ w.cfg m ≠ some (pinned c) ∧ src ∈ (w.tok m).accts ∧
    dst ∈ (w.tok m).accts ∧ src ≠ dst ∧ 1 ≤ (w.tok m).bal src ∧
    w' = { w with tok := upd w.tok m { (w.tok m) with
      bal := upd (upd (w.tok m).bal src ((w.tok m).bal src - 1)) dst ((w.tok m).bal dst + 1) } } := by
  simp only [step] at h
  split at h
  · rename_i hg
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
    exact ⟨g1, g2, g3, g4, g5, g6, (Option.some.inj h).symm⟩
  · cases h

theorem spoofExec_spec {p m : Key} (h : step c md w (.spoofExec p m) = some w') : w' = w := by
  simp only [step] at h
  split at h
  · split at h
    · exact (Option.some.inj h).symm
    · cases h
  · cases h

theorem directBurn_spec {m a s : Key} (h : step c md w (.directBurn m a s) = some w') :
    a ∈ (w.tok m).accts ∧ (w.tok m).owner a = s ∧ s ≠ c.E ∧ 1 ≤ (w.tok m).bal a ∧
    w' = { w with tok := upd w.tok m { (w.tok m) with
        bal := upd (w.tok m).bal a ((w.tok m).bal a - 1) } } := by
  simp only [step] at h
  split at h
  · rename_i hg
    obtain ⟨g1, g2, g3, g4⟩ := hg
    exact ⟨g1, g2, g3, g4, (Option.some.inj h).symm⟩
  · cases h

theorem burn_spec {p a s : Key} (h : step c md w (.burn p a s) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      s ≠ c.E ∧ pf.owner = c.E ∧ holds w r.mint a s ∧ pf.capital = 0 ∧
      w' = { w with recs := upd w.recs p none, tok := upd w.tok r.mint Tok.empty,
                    cfg := upd w.cfg r.mint none } := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg
      obtain ⟨g1, g2, g3, g4⟩ := hg
      exact ⟨r, pf, hr, hp, g1, g2, g3, g4, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem reconcile_spec {p : Key} (h : step c md w (.reconcile p) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      supply (w.tok r.mint) = 0 ∧ coreOk w.b pf pf.capital ∧ modeOk md pf.flags ∧
      w' = { w with pfl := upd w.pfl p (some { pf with capital := 0 }),
                    recs := upd w.recs p none, tok := upd w.tok r.mint Tok.empty,
                    cfg := upd w.cfg r.mint none,
                    b := { w.b with C := w.b.C - pf.capital, V := w.b.V - pf.capital,
                                    T := w.b.T - pf.capital } } := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg
      obtain ⟨g1, g2, g3⟩ := hg
      exact ⟨r, pf, hr, hp, g1, g2, g3, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem relayWithdraw_spec {p a s : Key} {amt : Nat} (h : step c md w (.relayWithdraw p a s amt) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      s ≠ c.E ∧ pf.owner = c.E ∧ holds w r.mint a s ∧ coreOk w.b pf amt ∧ modeOk md pf.flags ∧
      w' = { w with pfl := upd w.pfl p (some { pf with capital := pf.capital - amt }),
                    b := { w.b with C := w.b.C - amt, V := w.b.V - amt, T := w.b.T - amt } } := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg
      obtain ⟨g1, g2, g3, g4, g5⟩ := hg
      exact ⟨r, pf, hr, hp, g1, g2, g3, g4, g5, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem claim_spec {p a s : Key} {x : Nat} (h : step c md w (.claim p a s x) = some w') :
    ∃ r pf, w.recs p = some r ∧ w.pfl p = some pf ∧
      s ≠ c.E ∧ pf.owner = c.E ∧ holds w r.mint a s ∧ pf.flags.resolved = true ∧
      x ≤ w.b.R ∧ modeOk md pf.flags ∧
      w' = { w with
          pfl := upd w.pfl p (some { pf with capital := pf.capital + x,
                                             flags := { pf.flags with resolved := false } }),
          b := { w.b with R := w.b.R - x, C := w.b.C + x } } := by
  simp only [step] at h
  split at h
  · rename_i r pf hr hp
    split at h
    · rename_i hg
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
      exact ⟨r, pf, hr, hp, g1, g2, g3, g4, g5, g6, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem deposit_spec {p : Key} {amt : Nat} (h : step c md w (.deposit p amt) = some w') :
    ∃ pf, w.pfl p = some pf ∧
      w' = { w with pfl := upd w.pfl p (some { pf with capital := pf.capital + amt }),
                    b := { w.b with C := w.b.C + amt, V := w.b.V + amt, T := w.b.T + amt } } := by
  simp only [step] at h
  split at h
  · rename_i pf hp
    exact ⟨pf, hp, (Option.some.inj h).symm⟩
  · cases h

theorem crank_spec {p : Key} (h : step c md w (.crank p) = some w') :
    ∃ pf, w.pfl p = some pf ∧
      w' = { w with pfl := upd w.pfl p (some { pf with
        flags := { pf.flags with liqLock := false, stale := false, closing := false } }) } := by
  simp only [step] at h
  split at h
  · rename_i pf hp
    exact ⟨pf, hp, (Option.some.inj h).symm⟩
  · cases h

theorem coreEvent_spec {p : Key} {f : Flags} (h : step c md w (.coreEvent p f) = some w') :
    ∃ pf, w.pfl p = some pf ∧
      w' = { w with pfl := upd w.pfl p (some { pf with
        flags := { f with resolved := pf.flags.resolved || f.resolved } }) } := by
  simp only [step] at h
  split at h
  · rename_i pf hp
    exact ⟨pf, hp, (Option.some.inj h).symm⟩
  · cases h

theorem donate_spec {d : Nat} (h : step c md w (.donate d) = some w') :
    w' = { w with b := { w.b with T := w.b.T + d } } := by
  simp only [step] at h
  exact (Option.some.inj h).symm

theorem advMint_spec {m a s : Key} (h : step c md w (.advMint m a s) = some w') :
    w.cfg m = none ∧ s ≠ c.E ∧
    w' = { w with tok := upd w.tok m (mintTok s a),
                  cfg := upd w.cfg m (some ⟨s, s, s, some s⟩) } := by
  simp only [step] at h
  split at h
  · rename_i hg
    exact ⟨hg.1, hg.2, (Option.some.inj h).symm⟩
  · cases h

theorem advMintTo_spec {m a : Key} (h : step c md w (.advMintTo m a) = some w') :
    ∃ cf, w.cfg m = some cf ∧ cf.mintAuth ≠ none ∧ a ∈ (w.tok m).accts ∧
      w' = { w with tok := upd w.tok m { (w.tok m) with
          bal := upd (w.tok m).bal a ((w.tok m).bal a + 1) } } := by
  simp only [step] at h
  split at h
  · rename_i cf hc
    split at h
    · rename_i hg
      exact ⟨cf, hc, hg.1, hg.2, (Option.some.inj h).symm⟩
    · cases h
  · cases h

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
  obtain ⟨r, pf, _, _, _, _, _, hsrc, hdst, hne, _, _, hb, _, _, _, rfl⟩ := transfer_spec h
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
  obtain ⟨r, pf, _, _, _, _, _, hsrc, hdst, hne, _, hid, hb, _, _, _, rfl⟩ := transfer_spec h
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

/-- **B4** A transfer never changes the core buckets (C, I, R, S, F, V, T) nor any portfolio
    (in particular the escrow owner `E` stays). -/
theorem transfer_core_frame {p m src dst : Key}
    (h : step c md w (.transfer p m src dst) = some w') : w'.b = w.b ∧ w'.pfl = w.pfl := by
  obtain ⟨r, pf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := transfer_spec h
  exact ⟨rfl, rfl⟩

/-- **B5** Hook rejection is atomic: if the gate fails, the whole transfer reverts. -/
theorem transfer_atomic_on_gate {p m src dst : Key} {pf : Pfl} (hp : w.pfl p = some pf)
    (hg : gate pf.flags = false) : step c md w (.transfer p m src dst) = none := by
  cases hs : step c md w (.transfer p m src dst) with
  | none => rfl
  | some w' =>
    obtain ⟨r, pf', _, hp', _, _, hg', _⟩ := transfer_spec hs
    rw [hp] at hp'; cases hp'; rw [hg] at hg'; cases hg'

/-- **B6** A direct `Execute` with no transfer in flight changes nothing (no last-holder forgery). -/
theorem spoof_exec_no_effect {p m : Key} (h : step c md w (.spoofExec p m) = some w') : w' = w :=
  spoofExec_spec h

end TransferThms

/-! ===========================================================================
    PART C — conservation and insurance
    =========================================================================== -/

section Conservation
variable {c : Ctx} {md : Mode} {w w' : W}

/-- **C1 + C4** Every step preserves `C + I + R + S + F = V ∧ V ≤ T` and never changes `I`. -/
theorem step_conservation {op : Op} (hI : Inv w.b) (h : step c md w op = some w') :
    Inv w'.b ∧ w'.b.I = w.b.I := by
  unfold Inv at *
  cases op with
  | mint p m a s => obtain ⟨_, _, _, _, _, rfl⟩ := mint_spec h; exact ⟨hI, rfl⟩
  | openAcct m a o => obtain ⟨_, _, rfl⟩ := openAcct_spec h; exact ⟨hI, rfl⟩
  | transfer p m src dst =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := transfer_spec h
    exact ⟨hI, rfl⟩
  | plainTransfer m src dst =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := plainTransfer_spec h; exact ⟨hI, rfl⟩
  | spoofExec p m => rw [spoofExec_spec h]; exact ⟨hI, rfl⟩
  | directBurn m a s => obtain ⟨_, _, _, _, rfl⟩ := directBurn_spec h; exact ⟨hI, rfl⟩
  | burn p a s => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := burn_spec h; exact ⟨hI, rfl⟩
  | reconcile p =>
    obtain ⟨_, pf, _, _, _, ⟨h1, h2, h3, h4⟩, _, rfl⟩ := reconcile_spec h
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  | relayWithdraw p a s amt =>
    obtain ⟨_, pf, _, _, _, _, _, ⟨h1, h2, h3, h4⟩, _, rfl⟩ := relayWithdraw_spec h
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  | claim p a s x =>
    obtain ⟨_, pf, _, _, _, _, _, _, hx, _, rfl⟩ := claim_spec h
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · dsimp only; omega
    · dsimp only; omega
  | deposit p amt =>
    obtain ⟨pf, _, rfl⟩ := deposit_spec h
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  | crank p => obtain ⟨_, _, rfl⟩ := crank_spec h; exact ⟨hI, rfl⟩
  | coreEvent p f => obtain ⟨_, _, rfl⟩ := coreEvent_spec h; exact ⟨hI, rfl⟩
  | donate d =>
    rw [donate_spec h]; exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  | advMint m a s => obtain ⟨_, _, rfl⟩ := advMint_spec h; exact ⟨hI, rfl⟩
  | advMintTo m a => obtain ⟨_, _, _, _, rfl⟩ := advMintTo_spec h; exact ⟨hI, rfl⟩

/-- **C2** Conservation along any run. -/
theorem run_conservation {ops : List Op} (hI : Inv w.b) (h : run c md w ops = some w') :
    Inv w'.b ∧ w'.b.I = w.b.I := by
  induction ops generalizing w with
  | nil => simp only [run] at h; cases h; exact ⟨hI, rfl⟩
  | cons op ops ih =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i w1 h1
      have ⟨hI1, hEq1⟩ := step_conservation hI h1
      have ⟨hI2, hEq2⟩ := ih hI1 h
      exact ⟨hI2, hEq2.trans hEq1⟩

/-- The ops that move money (all others are bucket-identities). -/
def Op.money : Op → Bool
  | .reconcile _ | .relayWithdraw _ _ _ _ | .claim _ _ _ _ | .deposit _ _ | .donate _ => true
  | _ => false

/-- **C3** Every non-money NFT op (mint, transfers, spoof, burns, flags, adversarial mints) leaves
    all of C, I, R, S, F, V, T unchanged. -/
theorem nonmoney_ops_frame {op : Op} (hm : op.money = false) (h : step c md w op = some w') :
    w'.b = w.b := by
  cases op with
  | mint p m a s => obtain ⟨_, _, _, _, _, rfl⟩ := mint_spec h; rfl
  | openAcct m a o => obtain ⟨_, _, rfl⟩ := openAcct_spec h; rfl
  | transfer p m src dst => exact (transfer_core_frame h).1
  | plainTransfer m src dst => obtain ⟨_, _, _, _, _, _, rfl⟩ := plainTransfer_spec h; rfl
  | spoofExec p m => rw [spoofExec_spec h]
  | directBurn m a s => obtain ⟨_, _, _, _, rfl⟩ := directBurn_spec h; rfl
  | burn p a s => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := burn_spec h; rfl
  | crank p => obtain ⟨_, _, rfl⟩ := crank_spec h; rfl
  | coreEvent p f => obtain ⟨_, _, rfl⟩ := coreEvent_spec h; rfl
  | advMint m a s => obtain ⟨_, _, rfl⟩ := advMint_spec h; rfl
  | advMintTo m a => obtain ⟨_, _, _, _, rfl⟩ := advMintTo_spec h; rfl
  | reconcile _ | relayWithdraw _ _ _ _ | claim _ _ _ _ | deposit _ _ | donate _ =>
    simp [Op.money] at hm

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

/-- **D1 (core form)** Hook-free exit: the holder of an escrowed portfolio's NFT can relay ANY
    amount that core Op 7 would allow, whatever the gate flags are. The NFT layer adds exactly
    the holder check — no hook verdict, no transfer gate. -/
theorem relayWithdraw_hookFree_eq {p a s : Key} {amt : Nat} {r : Rec} {pf : Pfl}
    (hr : w.recs p = some r) (hp : w.pfl p = some pf) (hown : pf.owner = c.E)
    (hh : holds w r.mint a s) (hs : s ≠ c.E) (hok : coreOk w.b pf amt) :
    step c .hookFree w (.relayWithdraw p a s amt) =
      some { w with pfl := upd w.pfl p (some { pf with capital := pf.capital - amt }),
                    b := { w.b with C := w.b.C - amt, V := w.b.V - amt, T := w.b.T - amt } } := by
  simp only [step, hr, hp]
  rw [ite_eq_left ⟨hs, hown, hh, hok, Or.inl rfl⟩]

/-- Replace the gate flags of portfolio `p`. -/
def setFlags (w : W) (p : Key) (f : Flags) : W :=
  { w with pfl := upd w.pfl p ((w.pfl p).map fun pf => { pf with flags := f }) }

/-- **D2** In the hook-free design the relayed withdraw does not read the gate flags at all:
    its outcome on the buckets is identical for every flag value. -/
theorem exit_gate_independent {p a s : Key} {amt : Nat} (f : Flags) :
    (step c .hookFree w (.relayWithdraw p a s amt)).map W.b =
      (step c .hookFree (setFlags w p f) (.relayWithdraw p a s amt)).map W.b := by
  cases hr : w.recs p with
  | none => simp [step, setFlags, hr]
  | some r =>
    cases hp : w.pfl p with
    | none => simp [step, setFlags, hr, hp, upd]
    | some pf =>
      have hh : ∀ m, holds (setFlags w p f) m a s ↔ holds w m a s := fun _ => Iff.rfl
      simp only [step, setFlags, hr, hp, upd_same, Option.map_some]
      by_cases g : s ≠ c.E ∧ pf.owner = c.E ∧ holds w r.mint a s ∧ coreOk w.b pf amt
      · rw [ite_eq_left ⟨g.1, g.2.1, g.2.2.1, g.2.2.2, Or.inl rfl⟩,
            ite_eq_left ⟨g.1, g.2.1, (hh _).2 g.2.2.1, g.2.2.2, Or.inl rfl⟩]
        rfl
      · rw [ite_eq_right (fun h' => g ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩),
            ite_eq_right (fun h' => g ⟨h'.1, h'.2.1, (hh _).1 h'.2.2.1, h'.2.2.2.1⟩)]

end Liveness

section Brick
variable {c : Ctx} {w w' : W}

/-- One step of any kind, in the hook-in-exit-path variant, keeps a resolved portfolio resolved
    and never lowers its capital. -/
theorem brick_step {op : Op} {p : Key} {pf : Pfl} (hp : w.pfl p = some pf)
    (hres : pf.flags.resolved = true) (h : step c .hookInPath w op = some w') :
    ∃ pf', w'.pfl p = some pf' ∧ pf'.flags.resolved = true ∧ pf.capital ≤ pf'.capital := by
  have hgate : gate pf.flags = false := gate_false_of_resolved hres
  have keep : w'.pfl = w.pfl → ∃ pf', w'.pfl p = some pf' ∧ pf'.flags.resolved = true ∧
      pf.capital ≤ pf'.capital := fun e => ⟨pf, by rw [e, hp], hres, Nat.le_refl _⟩
  cases op with
  | mint q m a s =>
    obtain ⟨_, _, hq, _, _, rfl⟩ := mint_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
    · exact ⟨pf, by simp only [upd_ne _ _ e, hp], hres, Nat.le_refl _⟩
  | openAcct m a o => obtain ⟨_, _, rfl⟩ := openAcct_spec h; exact keep rfl
  | transfer q m src dst => exact keep (transfer_core_frame h).2
  | plainTransfer m src dst => obtain ⟨_, _, _, _, _, _, rfl⟩ := plainTransfer_spec h; exact keep rfl
  | spoofExec q m => exact keep (by rw [spoofExec_spec h])
  | directBurn m a s => obtain ⟨_, _, _, _, rfl⟩ := directBurn_spec h; exact keep rfl
  | burn q a s => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := burn_spec h; exact keep rfl
  | reconcile q =>
    obtain ⟨_, pf1, _, hq, _, _, hmd, rfl⟩ := reconcile_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      rw [modeOk_hookInPath_iff, hgate] at hmd; cases hmd
    · exact ⟨pf, by simp only [upd_ne _ _ e, hp], hres, Nat.le_refl _⟩
  | relayWithdraw q a s amt =>
    obtain ⟨_, pf1, _, hq, _, _, _, _, hmd, rfl⟩ := relayWithdraw_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      rw [modeOk_hookInPath_iff, hgate] at hmd; cases hmd
    · exact ⟨pf, by simp only [upd_ne _ _ e, hp], hres, Nat.le_refl _⟩
  | claim q a s x =>
    obtain ⟨_, pf1, _, hq, _, _, _, _, _, hmd, rfl⟩ := claim_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      rw [modeOk_hookInPath_iff, hgate] at hmd; cases hmd
    · exact ⟨pf, by simp only [upd_ne _ _ e, hp], hres, Nat.le_refl _⟩
  | deposit q amt =>
    obtain ⟨pf1, hq, rfl⟩ := deposit_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      exact ⟨_, upd_same _ _ _, hres, Nat.le_add_right _ _⟩
    · exact ⟨pf, by simp only [upd_ne _ _ e, hp], hres, Nat.le_refl _⟩
  | crank q =>
    obtain ⟨pf1, hq, rfl⟩ := crank_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      exact ⟨_, upd_same _ _ _, hres, Nat.le_refl _⟩
    · exact ⟨pf, by simp only [upd_ne _ _ e, hp], hres, Nat.le_refl _⟩
  | coreEvent q f =>
    obtain ⟨pf1, hq, rfl⟩ := coreEvent_spec h
    by_cases e : p = q
    · subst e; rw [hp] at hq; cases hq
      exact ⟨_, upd_same _ _ _, by simp [hres], Nat.le_refl _⟩
    · exact ⟨pf, by simp only [upd_ne _ _ e, hp], hres, Nat.le_refl _⟩
  | donate d => exact keep (by rw [donate_spec h])
  | advMint m a s => obtain ⟨_, _, rfl⟩ := advMint_spec h; exact keep rfl
  | advMintTo m a => obtain ⟨_, _, _, _, rfl⟩ := advMintTo_spec h; exact keep rfl

/-- **D3** Hook in the exit path ⇒ permanent brick: once a resolved-payout receipt is present,
    NO sequence of ops (by anyone, including adversarial core events and keeper cranks) ever
    clears it or lowers the portfolio's capital — the holder can never exit. -/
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
    PART E — mint / burn uniqueness (portfolio persistence, burned records)
    =========================================================================== -/

section Uniqueness
variable {c : Ctx} {md : Mode} {w w' : W}

/-- A portfolio, once created, is never removed (Lean `CloseAccount` stamps `MAGIC_CLOSED`;
    `InitPortfolio` needs a fresh account). -/
theorem step_pfl_persist {op : Op} {p : Key} (hp : w.pfl p ≠ none)
    (h : step c md w op = some w') : w'.pfl p ≠ none := by
  have keep : w'.pfl = w.pfl → w'.pfl p ≠ none := fun e => by rw [e]; exact hp
  have viaUpd : ∀ (q : Key) (v : Pfl), w'.pfl = upd w.pfl q (some v) → w'.pfl p ≠ none := by
    intro q v e
    rw [e]
    by_cases hq : p = q
    · subst hq; simp
    · rw [upd_ne _ _ hq]; exact hp
  cases op with
  | mint q m a s => obtain ⟨_, _, _, _, _, rfl⟩ := mint_spec h; exact viaUpd q _ rfl
  | openAcct m a o => obtain ⟨_, _, rfl⟩ := openAcct_spec h; exact keep rfl
  | transfer q m src dst => exact keep (transfer_core_frame h).2
  | plainTransfer m src dst => obtain ⟨_, _, _, _, _, _, rfl⟩ := plainTransfer_spec h; exact keep rfl
  | spoofExec q m => rw [spoofExec_spec h]; exact hp
  | directBurn m a s => obtain ⟨_, _, _, _, rfl⟩ := directBurn_spec h; exact keep rfl
  | burn q a s => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := burn_spec h; exact keep rfl
  | reconcile q => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := reconcile_spec h; exact viaUpd q _ rfl
  | relayWithdraw q a s amt =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := relayWithdraw_spec h; exact viaUpd q _ rfl
  | claim q a s x => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := claim_spec h; exact viaUpd q _ rfl
  | deposit q amt => obtain ⟨_, _, rfl⟩ := deposit_spec h; exact viaUpd q _ rfl
  | crank q => obtain ⟨_, _, rfl⟩ := crank_spec h; exact viaUpd q _ rfl
  | coreEvent q f => obtain ⟨_, _, rfl⟩ := coreEvent_spec h; exact viaUpd q _ rfl
  | donate d => rw [donate_spec h]; exact hp
  | advMint m a s => obtain ⟨_, _, rfl⟩ := advMint_spec h; exact keep rfl
  | advMintTo m a => obtain ⟨_, _, _, _, rfl⟩ := advMintTo_spec h; exact keep rfl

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

/-- **E2** A portfolio address is bound to an NFT at most once, ever: after any run, minting a
    second NFT on a portfolio that already existed always reverts. -/
theorem portfolio_bound_at_most_once {ops : List Op} {p : Key} (hp : w.pfl p ≠ none)
    (h : run c md w ops = some w') (m a s : Key) : step c md w' (.mint p m a s) = none := by
  cases hs : step c md w' (.mint p m a s) with
  | none => rfl
  | some w'' =>
    obtain ⟨_, _, hnone, _⟩ := mint_spec hs
    exact absurd hnone (run_pfl_persist hp h)

/-- **E4** After Burn or Reconcile the record is gone, so nobody can act on the portfolio through
    an NFT any more (a look-alike mint re-created at the burned address authorizes nothing). -/
theorem burned_authorizes_nothing {p a s : Key}
    (h : step c md w (.burn p a s) = some w' ∨ step c md w (.reconcile p) = some w') :
    ∀ s', ¬ canAct c w' p s' := by
  intro s' ⟨_, r, _, _, hr, _⟩
  rcases h with h | h
  · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := burn_spec h
    simp at hr
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := reconcile_spec h
    simp at hr

end Uniqueness

end Percolator.NftMath
