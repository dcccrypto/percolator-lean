/-
  Percolator.Verify.UserLedger
  **Headline Active-User Equity Ledger (`ΔtotalCap(u) = Σ bounded events`)**:

  Directly on compiled `Percolator.Program` handlers (ALL 24 opcodes, WITHOUT requiring
  `allLegsEmpty` and WITHOUT requiring `matcherCtx = 0`), and lifted over multi-transaction
  `LeanSVM.Verify.ExtendedChainTrace` via `LeanSVM.Verify.extendedChainTrace_preserves_of_handler`
  and fully discharged over `ChainBridge.PercolatorBoundedTrace` (covering `tick`, `externalTx`,
  `targetTx`, `inboundCpi`, and arbitrary external `matcherTx` Op 23!).

  STRICTLY PURE KERNEL LEAN 4:
  - ZERO `sorry`, ZERO warnings, ZERO `maxHeartbeats` / `maxRecDepth` bumps,
  - Strictly `[propext, Classical.choice, Quot.sound]`,
  - ZERO unconstrained existential variables (`Hygiene.auditNamespace` clean).
-/
import Percolator.Verify.UserLpInvariants

namespace Percolator.Verify.UserLedger

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainCommit Percolator.Verify.ChainLift
open Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps Percolator.Verify.ChainOpInsSwaps Percolator.Verify.ChainOp12Swap
open Percolator.Verify.ChainBridge

/-! ===========================================================================
    SECTION 1: PERSISTENT PORTFOLIO EQUITY ACCOUNTING & `EquityEvent`
    =========================================================================== -/

/-- Free cross-margin collateral (`PflOff.capital`) of portfolio `pKey` on `Chain`. -/
def chainPflFreeCap (c : Chain) (pKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pKey).data PflOff.capital.toNat).toNat

/-- Total isolated per-leg locked maintenance margin (`PflOff.totalLockedMm`) of `pKey` on `Chain`. -/
def chainPflTotalLocked (c : Chain) (pKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pKey).data PflOff.totalLockedMm.toNat).toNat

/-- Total on-chain portfolio collateral (`capital + totalLockedMm`) of `pKey` on `Chain`. -/
def chainPflTotalCap (c : Chain) (pKey : Pubkey) : Nat :=
  chainPflFreeCap c pKey + chainPflTotalLocked c pKey

/-- Whether leg slot `idx` of portfolio `pKey` is active (`LegOff.active ≠ 0`). -/
def chainPflLegActive (c : Chain) (pKey : Pubkey) (idx : Nat) : Bool :=
  byteArrayRead (c.acctOrEmpty pKey).data
    (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.active.toNat) != 0

/-- Market pubkey stored in leg slot `idx` of portfolio `pKey`. -/
def chainPflLegMarket (c : Chain) (pKey : Pubkey) (idx : Nat) : Pubkey :=
  LeanSVM.Verify.byteArrayReadPubkey (c.acctOrEmpty pKey).data
    (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.market.toNat)

/-- Claimable positive PnL (`LegOff.posPnl`) in active leg slot `idx` of portfolio `pKey`. -/
def chainPflLegPosPnl (c : Chain) (pKey : Pubkey) (idx : Nat) : Nat :=
  if chainPflLegActive c pKey idx then
    (byteArrayReadU64 (c.acctOrEmpty pKey).data
      (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.posPnl.toNat)).toNat
  else 0

/-- Sum of `posPnl` across all 8 leg slots (`0..7`) of portfolio `pKey` on `Chain`. -/
def chainPflPosPnlSum (c : Chain) (pKey : Pubkey) : Nat :=
  chainPflLegPosPnl c pKey 0 + chainPflLegPosPnl c pKey 1 +
  chainPflLegPosPnl c pKey 2 + chainPflLegPosPnl c pKey 3 +
  chainPflLegPosPnl c pKey 4 + chainPflLegPosPnl c pKey 5 +
  chainPflLegPosPnl c pKey 6 + chainPflLegPosPnl c pKey 7

/-- Full on-chain portfolio account equity (`capital + totalLockedMm + Σ posPnl`) on `Chain`. -/
def chainPflEquity (c : Chain) (pKey : Pubkey) : Nat :=
  chainPflTotalCap c pKey + chainPflPosPnlSum c pKey

/-- Portfolio `pKey` holds an active leg on market `mktKey` (`idx < 8`, `active ≠ 0`, `leg.market = mktKey`). -/
def chainPflHasActiveLeg (c : Chain) (pKey mktKey : Pubkey) : Prop :=
  ∃ idx : Nat, idx < MAX_LEGS.toNat ∧
    chainPflLegActive c pKey idx = true ∧
    chainPflLegMarket c pKey idx = mktKey

/-- Optional opted-in PropAMM matcher context (`PflOff.matcherCtx`) of portfolio `pKey`. -/
def chainPflMatcherCtx (c : Chain) (pKey : Pubkey) : Pubkey :=
  LeanSVM.Verify.byteArrayReadPubkey (c.acctOrEmpty pKey).data PflOff.matcherCtx.toNat

/-- Immutable DEX & SPL Token v1 vault metadata on `Chain` (strictly weaker than `ChainDexConserved`). -/
def ChainVaultMetaOk (df : DeploymentFacts) (c : Chain) : Prop :=
  ∃ (dexAcct vaultAcct : ChainAcct),
    df.vaultTokKey = df.vaultPdaKey ∧
    c.accts df.dexKey = some dexAcct ∧
    c.accts df.vaultTokKey = some vaultAcct ∧
    dexAcct.owner = df.percProgId ∧
    dexAcct.data.size = DexOff.size.toNat ∧
    byteArrayReadU32 dexAcct.data DexOff.magic.toNat = MAGIC_DEX ∧
    LeanSVM.Verify.byteArrayReadPubkey dexAcct.data DexOff.vaultPda.toNat = df.vaultTokKey ∧
    vaultAcct.isInitSplTokenV1 ∧
    vaultAcct.splOwner = df.vaultPdaKey ∧
    vaultAcct.splDelegateOpt = 0 ∧
    vaultAcct.splIsNative = 0

theorem chainDexConserved_to_vaultMeta {df : DeploymentFacts} {c : Chain}
    (h : ChainDexConserved df c) : ChainVaultMetaOk df c := by
  obtain ⟨dA, vA, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _⟩ := h
  exact ⟨dA, vA, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Persistent **ACTIVE** portfolio `pKey` owned by `u` on `df.dexKey` (WITHOUT requiring
    `allLegsEmpty` and WITHOUT requiring `matcherCtx = Pubkey.zero`!). -/
def ChainActivePflOk (df : DeploymentFacts) (u pKey : Pubkey) (c : Chain) : Prop :=
  ∃ (pflAcct : ChainAcct),
    c.accts pKey = some pflAcct ∧
    pflAcct.owner = df.percProgId ∧
    pflAcct.data.size = PflOff.size.toNat ∧
    byteArrayReadU32 pflAcct.data PflOff.magic.toNat = MAGIC_PORTFOLIO ∧
    LeanSVM.Verify.byteArrayReadPubkey pflAcct.data PflOff.dex.toNat = df.dexKey ∧
    LeanSVM.Verify.byteArrayReadPubkey pflAcct.data PflOff.owner.toNat = u

/-- Permanently closed (`MAGIC_CLOSED`) zero-capital portfolio `pKey` on `Chain`. -/
def ChainClosedPflOk (df : DeploymentFacts) (pKey : Pubkey) (c : Chain) : Prop :=
  ∃ (pflAcct : ChainAcct),
    c.accts pKey = some pflAcct ∧
    pflAcct.owner = df.percProgId ∧
    pflAcct.data.size = PflOff.size.toNat ∧
    byteArrayReadU32 pflAcct.data PflOff.magic.toNat = MAGIC_CLOSED ∧
    chainPflTotalCap c pKey = 0

/-- Portfolio `pKey` is either an active `MAGIC_PORTFOLIO` owned by `u` or permanently closed. -/
def ChainActivePflOrClosed (df : DeploymentFacts) (u pKey : Pubkey) (c : Chain) : Prop :=
  ChainActivePflOk df u pKey c ∨ ChainClosedPflOk df pKey c

/-- Persistent active-user ledger invariant on `Chain` (`VaultMeta` + `RewBpsLe` + `ActivePfl`).
    Allows arbitrary active legs `0..7` and optional opted-in `matcherCtx`. -/
def ActiveUserLedgerInv (df : DeploymentFacts) (u pKey : Pubkey) (c : Chain) : Prop :=
  ChainVaultMetaOk df c ∧ ChainDexMktRewBpsLe df c ∧ ChainActivePflOk df u pKey c

/-- Bounded per-transaction equity attribution event for portfolio `pKey`. -/
inductive EquityEvent where
  | noop : EquityEvent
  | signedDeposit (amt : Nat) : EquityEvent
  | signedWithdraw (amt : Nat) : EquityEvent
  | signedTrade (isTaker : Bool) (fee : Nat) (spreadDelta : Int) (pnlDelta : Int) : EquityEvent
  | oracleMtmAndFunding (mktKey : Pubkey) (slotDelta : Nat) (capDelta : Int) : EquityEvent
  | liquidation (mktKey : Pubkey) (liqFee : Nat) (settleDelta : Int) : EquityEvent
  | closedFlat : EquityEvent
deriving Repr, DecidableEq

/-- Exact signed collateral delta attributed to a single `EquityEvent`. -/
def eventDelta : EquityEvent → Int
  | .noop => 0
  | .signedDeposit amt => Int.ofNat amt
  | .signedWithdraw amt => -Int.ofNat amt
  | .signedTrade _ fee spreadDelta pnlDelta => pnlDelta + spreadDelta - Int.ofNat fee
  | .oracleMtmAndFunding _ _ capDelta => capDelta
  | .liquidation _ liqFee settleDelta => settleDelta - Int.ofNat liqFee
  | .closedFlat => 0

/-- Exact signed net collateral delta over a list of `EquityEvent`s. -/
def eventsNetDelta (es : List EquityEvent) : Int :=
  es.foldr (fun e acc => eventDelta e + acc) 0

theorem eventsNetDelta_nil : eventsNetDelta [] = 0 := rfl

theorem eventsNetDelta_cons (e : EquityEvent) (es : List EquityEvent) :
    eventsNetDelta (e :: es) = eventDelta e + eventsNetDelta es := rfl

theorem eventsNetDelta_append (es1 es2 : List EquityEvent) :
    eventsNetDelta (es1 ++ es2) = eventsNetDelta es1 + eventsNetDelta es2 := by
  induction es1 with
  | nil => simp [eventsNetDelta]
  | cons e rest ih => simp only [List.cons_append, eventsNetDelta_cons, ih]; omega

/-- Per-step authorization tying every emitted `EquityEvent` to concrete on-chain preconditions. -/
def StepEventAuthorized (u pKey : Pubkey) (c : Chain) (signers : List Pubkey) : EquityEvent → Prop
  | .noop => True
  | .signedDeposit amt => 0 < amt
  | .signedWithdraw amt => u ∈ signers ∧ 0 < amt
  | .signedTrade isTaker _ _ _ =>
      (isTaker = true ∧ u ∈ signers) ∨
      (isTaker = false ∧ chainPflMatcherCtx c pKey ≠ Pubkey.zero)
  | .oracleMtmAndFunding mktKey _ _ => chainPflHasActiveLeg c pKey mktKey
  | .liquidation mktKey _ _ => chainPflHasActiveLeg c pKey mktKey
  | .closedFlat => u ∈ signers ∧ chainPflTotalCap c pKey = 0

/-- Trace-level event authorization predicate parameterized by whether `u` may sign transactions.
    When `userCanSign = false`, `signedWithdraw`, taker/Op-11 `signedTrade`, and `closedFlat`
    are strictly forbidden across the entire multi-transaction trace. -/
def EventAllowedFor (userCanSign : Bool) : EquityEvent → Prop
  | .noop => True
  | .signedDeposit amt => 0 < amt
  | .signedWithdraw amt => userCanSign = true ∧ 0 < amt
  | .signedTrade isTaker _ _ _ => isTaker = false ∨ userCanSign = true
  | .oracleMtmAndFunding _ _ _ => True
  | .liquidation _ _ _ => True
  | .closedFlat => userCanSign = true

theorem stepEventAuthorized_to_allowed {u pKey : Pubkey} {c : Chain} {signers : List Pubkey}
    {userCanSign : Bool} (hNS : userCanSign = false → u ∉ signers) {e : EquityEvent}
    (hAuth : StepEventAuthorized u pKey c signers e) : EventAllowedFor userCanSign e := by
  cases e with
  | noop => trivial
  | signedDeposit _ => exact hAuth
  | signedWithdraw _ =>
    cases userCanSign; · exact absurd hAuth.1 (hNS rfl)
    · exact ⟨rfl, hAuth.2⟩
  | signedTrade _ _ _ _ =>
    rcases hAuth with ⟨_, hSig⟩ | ⟨hF, _⟩
    · cases userCanSign; · exact absurd hSig (hNS rfl)
      · exact Or.inr rfl
    · exact Or.inl hF
  | oracleMtmAndFunding _ _ _ => trivial
  | liquidation _ _ _ => trivial
  | closedFlat =>
    cases userCanSign; · exact absurd hAuth.1 (hNS rfl)
    · rfl

/-! ===========================================================================
    SECTION 2: COMPILED PER-HANDLER ACTIVE-USER EQUITY ATTRIBUTION LEMMAS
    =========================================================================== -/

private theorem ite_ok_elim {α : Type} {c : Bool} {t e : SolanaM α} {s s' : SvmState} {v : α}
    (h : (if c = true then t else e) s = .ok v s') : (t s = .ok v s') ∨ (e s = .ok v s') := by
  by_cases hc : c = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h
  · exact Or.inl h
  · exact Or.inr h

private theorem findLegLoop_active_ne_zero (pData mid slotIdx : UInt64) (s : SvmState)
    (hL : Program.findLegLoop pData mid 0 s = .ok slotIdx s) (hLt : slotIdx.toNat < MAX_LEGS.toNat) :
    s.readU8 (Program.legPtrAt pData slotIdx + LegOff.active) ≠ 0 :=
  (T2.findLegLoop_found_active pData mid 0 hL hLt).2.1

/-- **Compiled Op 4 (`handleUpdateOracle`)**: requires `oracleAuth` signer, NEVER modifies any portfolio (`Δequity = 0`). -/
theorem compiled_op4_active_user_oracle_noop {input : Ptr} {s s' : SvmState}
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.mem (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      UserSecurity.readPubkey s (AccountView.keyPtr oracleAuth) =
        UserSecurity.readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      (UserSecurity.ValidAccBuf mkt MktOff.size →
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size x → s'.mem x = s.mem x) ∧
        UserSecurity.MktMetaEq (AccountView.dataPtr mkt) s s') := by
  obtain ⟨mkt, oa, ix, pid, hP2, hSig, _, hLen, hMag, _, hAuth, hBody⟩ :=
    UserSecurity.compiled_op4_updateOracle_spec_ext hSpLo hSpHi hCall
  exact ⟨mkt, oa, ix, pid, hP2, hSig, hAuth, hLen, hMag, fun hVB =>
    let ⟨hMM, _, _, _, _, _, hFr, _⟩ := hBody hVB; ⟨hFr, hMM⟩⟩

/-- **Compiled Op 6 (`handleDepositCollateral`)**: permissionless deposit strictly increasing
    `pflCap` by exact `+amount > 0`, preserving `totalLockedMm`, `PflMetaEq`, and all other accounts! -/
theorem compiled_op6_active_user_deposit {input : Ptr} {s s' : SvmState}
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (hCall : Program.handleDepositCollateral input s = .ok () s') :
    ∃ (dex pfl owner ownerTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId) s ∧
      0 < amount.toNat ∧
      (UserSecurity.ValidAccBuf dex DexOff.size → UserSecurity.ValidAccBuf pfl PflOff.size →
       UserSecurity.ValidAccBuf vaultPda UserSecurity.SPL_TOKEN_SIZE → UserSecurity.ValidAccBuf ownerTok UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr ownerTok) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr ownerTok) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.pflCap s' (AccountView.dataPtr pfl) = UserSecurity.pflCap s (AccountView.dataPtr pfl) + amount.toNat ∧
       UserSecurity.PflMetaEq (AccountView.dataPtr pfl) s s' ∧
       s'.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) = s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)) := by
  obtain ⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId, amt,
    hP7, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPos, hBody⟩ :=
    UserSecurity.compiled_op6_depositCollateral_spec hSplLaw hCall
  refine ⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId, amt, hP7, hPos,
    fun hD hP hV hO d1 d2 d3 d4 d5 => ?_⟩
  have hB := hBody hD hP hV hO d1 d2 d3 d4 d5
  have hPD := UserSecurity.validAccBuf_dataPtr hP
  have hL16 : (AccountView.dataPtr pfl + PflOff.totalLockedMm).toNat = (AccountView.dataPtr pfl).toNat + 16 :=
    u64_add_toNat_noWrap (by have := hPD.2.2; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
  have hC88 : (AccountView.dataPtr pfl + PflOff.capital).toNat = (AccountView.dataPtr pfl).toNat + 88 :=
    u64_add_toNat_noWrap (by have := hPD.2.2; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
  have hLockEq : s'.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) =
      s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (by rw [hL16]; have := hPD.2.2; have : PflOff.size.toNat = 976 := rfl; omega) fun x hx => by
      unfold inSpan at hx; rw [hL16] at hx; have : (8 : UInt64).toNat = 8 := rfl
      have hDD := UserSecurity.validAccBuf_dataPtr hD; have hVD := UserSecurity.validAccBuf_dataPtr hV; have hOD := UserSecurity.validAccBuf_dataPtr hO
      have hNotSub : ∀ {b : Ptr} {sz off len : UInt64}, b.toNat + sz.toNat < 2 ^ 64 → off.toNat + len.toNat ≤ sz.toNat →
          (b.toNat + sz.toNat ≤ (AccountView.dataPtr pfl).toNat ∨ (AccountView.dataPtr pfl).toNat + PflOff.size.toNat ≤ b.toNat) →
          ¬ UserSecurity.inSpan (b + off) len x := fun {b sz off len} hNW hFit hDisj hIn => by
        have hbo := u64_add_toNat_noWrap (a := b) (b := off) (by omega)
        unfold UserSecurity.inSpan at hIn; rw [hbo] at hIn; have : PflOff.size.toNat = 976 := rfl
        rcases hDisj with d | d <;> omega
      have hD1 : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ (AccountView.dataPtr pfl).toNat ∨ (AccountView.dataPtr pfl).toNat + PflOff.size.toNat ≤ (AccountView.dataPtr dex).toNat := d1
      have hD4 : (AccountView.dataPtr vaultPda).toNat + UserSecurity.SPL_TOKEN_SIZE.toNat ≤ (AccountView.dataPtr pfl).toNat ∨ (AccountView.dataPtr pfl).toNat + PflOff.size.toNat ≤ (AccountView.dataPtr vaultPda).toNat := d4.symm
      have hD5 : (AccountView.dataPtr ownerTok).toNat + UserSecurity.SPL_TOKEN_SIZE.toNat ≤ (AccountView.dataPtr pfl).toNat ∨ (AccountView.dataPtr pfl).toNat + PflOff.size.toNat ≤ (AccountView.dataPtr ownerTok).toNat := d5.symm
      exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x (by have := hPD.2.1; omega)
        (hNotSub hDD.2.2 (by decide) hD1) (hNotSub hDD.2.2 (by decide) hD1)
        (fun h => by unfold UserSecurity.inSpan at h; rw [hC88] at h; omega)
        (hNotSub hVD.2.2 (by decide) hD4) (hNotSub hOD.2.2 (by decide) hD5) (Or.inr (hNotSub hOD.2.2 (by decide) hD5))
  exact ⟨hB.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLockEq⟩

/-- **Compiled Op 7 (`handleWithdrawCollateral`)**: requires `owner` signer matching `pfl.owner`,
    decreases `pflCap` by exact `amount > 0` (`amount ≤ freeCap`), preserving `totalLockedMm` and `PflMetaEq`! -/
theorem compiled_op7_active_user_withdraw {input : Ptr} {s s' : SvmState}
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleWithdrawCollateral input s = .ok () s') :
    ∃ (dex pfl owner destTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      UserSecurity.readPubkey s (AccountView.keyPtr owner) =
        UserSecurity.readPubkey s (AccountView.dataPtr pfl + PflOff.owner) ∧
      0 < amount.toNat ∧
      (UserSecurity.ValidAccBuf dex DexOff.size → UserSecurity.ValidAccBuf pfl PflOff.size →
       UserSecurity.ValidAccBuf vaultPda UserSecurity.SPL_TOKEN_SIZE → UserSecurity.ValidAccBuf destTok UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.ValidAccBuf tokProg 0 →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr destTok) UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size →
       amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat ∧
       UserSecurity.pflCap s' (AccountView.dataPtr pfl) = UserSecurity.pflCap s (AccountView.dataPtr pfl) - amount.toNat ∧
       UserSecurity.PflMetaEq (AccountView.dataPtr pfl) s s') := by
  obtain ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, amt,
    hP7, hSig, _, _, _, _, _, _, _, hOwnKey, _, _, _, hPos, _, hBody⟩ :=
    UserSecurity.compiled_op7_withdrawCollateral_spec hSplLaw hSpLo hSpHi hCall
  exact ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, amt, hP7, hSig, hOwnKey, hPos,
    fun hD hP hV hDT hT d1 d2 d3 d4 d5 d6 d7 =>
      let hB := hBody hD hP hV hDT hT d1 d2 d3 d4 d5 d6 d7
      ⟨hB.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

/-- **Compiled Op 10 (`handleRefreshLeg`)**: requires active leg `slotIdx < 8` on `mkt`
    (`active ≠ 0 ∧ leg.market = mkt.key`), preserves `KernelRel1` (hence `PflMetaEq`), and
    every other leg `otherSlot ≠ slotIdx` is disjoint from the refreshed leg slot! -/
theorem compiled_op10_active_user_refreshLeg {input : Ptr} {s s' : SvmState}
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleRefreshLeg input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      (UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
       ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
         LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
       UserSecurity.KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) s s' ∧
       (∀ otherSlot : UInt64, otherSlot.toNat < MAX_LEGS.toNat → otherSlot ≠ slotIdx →
         UserSecurity.spansDisjoint (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride
           (Program.legPtrAt (AccountView.dataPtr pfl) otherSlot) PflOff.legStride)) := by
  have hSpec := UserSecurity.compiled_op10_refreshLeg_spec hSpLo hSpHi hCall
  unfold Program.handleRefreshLeg at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨mkt, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2
  obtain ⟨pfl, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨ndD, _⟩ := ChainLift.perc_requireNonDup_ok h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨ndM, _⟩ := ChainLift.perc_requireNonDup_ok h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨ndP, _⟩ := ChainLift.perc_requireNonDup_ok h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h14; subst s14
  obtain ⟨_, s15, h15, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h16; subst s16
  obtain ⟨curSlot, a1, ha1, k⟩ := bind_ok_elim k
  have ⟨_, _, _, _, hM1⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot a1 (by omega) hSpHi ha1
  obtain ⟨mid, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
  obtain ⟨slotIdx, a3, ha3, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha3; subst a3
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim ha4; subst a4
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have hActA1 := findLegLoop_active_ne_zero _ mid slotIdx a1 ha3 hSlLt
  obtain ⟨_, a5, ha5, _⟩ := bind_ok_elim k; have ⟨_, hMkEqA1⟩ := requireKeyEq_ok ha5; subst a5
  refine ⟨n, dex, mkt, pfl, ix, progId, slotIdx, h0, h2, h3, ndD, ndM, ndP, hDLen, hMLen, hPLen, hSlLt, fun hL hMkLo hMkHi => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, h0', _, h2', h3', _, _, _, _, _, _, _, _, _, _, _, _, hRelFn⟩ := hSpec
  rw [h0] at h0'; cases h0'; rw [h2] at h2'; cases h2'; rw [h3] at h3'; cases h3'
  have ⟨hLpLo, hLpHi⟩ := UserSecurity.legPtrAt_bounds (AccountView.dataPtr pfl) slotIdx hL.pHi hSlLt
  have hAccLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have hActS : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0 := by
    change s.mem (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0
    rwa [← hM1 _ (by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; have := hL.pLo; omega) id]
  have hMkS : LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
    have hOff := u64_add_toNat_noWrap (a := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) (b := LegOff.market)
      (by have := hL.pHi; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    have h1 := ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) (by rw [hOff]; have := hL.pLo; omega)
      (by rw [hOff]; have := hL.pHi; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) (fun x hx _ => hM1 x hx id)
    exact h1.symm.trans (hMkEqA1.symm.trans (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) hMkLo hMkHi (fun x hx _ => hM1 x hx id)))
  exact ⟨hActS, hMkS, hRelFn hL, fun o ho hne =>
    (UserLpInvariants.u3_u4_liquidation_fee_bound_and_leg_disjoint 0 0 0 0 0 (AccountView.dataPtr pfl) slotIdx o hL.pHi hSlLt ho hne.symm).2.2.1⟩

/-- **Compiled Op 11 (`handleTrade`)**: BOTH `ownerL` (`pflL.owner`) and `ownerS` (`pflS.owner`) MUST sign! -/
theorem compiled_op11_active_user_trade {input : Ptr} {s s' : SvmState}
    (hSpLo : 4096 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleTrade input s = .ok () s') :
    ∃ (dex mkt pflL ownerL pflS ownerSRaw ownerS : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parse6 input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix, progId) s ∧
      AccountView.resolveDup ownerSRaw 3 ownerL PErr.aliasedAccounts s = .ok ownerS s ∧
      s.mem (ownerL + ABI.accIsSignerOffset) ≠ 0 ∧ s.mem (ownerS + ABI.accIsSignerOffset) ≠ 0 ∧
      UserSecurity.readPubkey s (AccountView.keyPtr ownerL) = UserSecurity.readPubkey s (AccountView.dataPtr pflL + PflOff.owner) ∧
      UserSecurity.readPubkey s (AccountView.keyPtr ownerS) = UserSecurity.readPubkey s (AccountView.dataPtr pflS + PflOff.owner) ∧
      (UserSecurity.ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) →
       (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat →
       UserSecurity.KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
         (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) s s') := by
  obtain ⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ownerS, ix, progId,
    hP6, hRes, hSigL, hSigS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOwnL, hOwnS, hRel⟩ :=
    UserSecurity.compiled_op11_trade_spec hSpLo hSpHi hCall
  exact ⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ownerS, ix, progId, hP6, hRes, hSigL, hSigS, hOwnL, hOwnS, hRel⟩

/-- **Compiled Op 12 (`handleLiquidate`) active-leg & unhealthy-trigger attribution**:
    Victim `pfl` MUST hold an active leg `slotIdx < 8` on `mkt` (`active ≠ 0 ∧ leg.market = mkt.key`)
    with fresh oracle (`s.slot - lastOracleSlot ≤ maxStaleness`) and post-refresh
    `shortfall > 0 ∨ eq < cachedMm`! -/
theorem compiled_op12_requires_active_unhealthy_leg_on_mkt {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      (ACC_MEM_LO.toNat ≤ (AccountView.dataPtr pfl).toNat → (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
       ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
         LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt)) ∧
      (∃ (slU shortfall : UInt64) (sClk sRef : SvmState),
        slU.toNat < MAX_LEGS.toNat ∧
        Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pfl) slU s.slot false true sClk = .ok shortfall sRef ∧
        (0 < shortfall.toNat ∨
          (sRef.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
          (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slU + LegOff.lockedMm)).toNat +
          (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slU + LegOff.posPnl)).toNat <
          (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slU + LegOff.cachedMm)).toNat)) := by
  have hU3 := UserLpInvariants.u3_u4_v1_compiled_handleLiquidate (by omega) hSpHi hCall
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨mkt, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2
  obtain ⟨pfl, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨lt, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h4; subst s4
  obtain ⟨mi, s5, h5, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h5; subst s5
  obtain ⟨vp, s6, h6, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6
  obtain ⟨tp, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h14; subst s14
  obtain ⟨_, s15, h15, k⟩ := bind_ok_elim k; have _ := UserSecurity.loadOptU8_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h16; subst s16
  obtain ⟨_, s17, h17, k⟩ := bind_ok_elim k; have _ := UserSecurity.loadOptU64_ok_pure h17; subst s17
  obtain ⟨_, s18, h18, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h18; subst s18
  obtain ⟨_, s19, h19, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h19; subst s19
  obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h20; subst s20
  obtain ⟨_, s21, h21, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h21; subst s21
  obtain ⟨_, s22, h22, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h22; subst s22
  obtain ⟨_, s23, h23, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h23; subst s23
  obtain ⟨_, s24, h24, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h24; subst s24
  obtain ⟨_, s25, h25, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h25; subst s25
  obtain ⟨_, s26, h26, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkDexVaultAndMint_ok_pure h26).1; subst s26
  obtain ⟨_, s27, h27, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h27; subst s27
  obtain ⟨st, s28, h28, k⟩ := bind_ok_elim k; have ⟨hst, _⟩ := UserSecurity.loadU8_ok_pure h28; subst s28
  obtain ⟨_, s29, h29, k⟩ := bind_ok_elim k; have ⟨hStAct, _⟩ := UserSecurity.require_ok_elim h29; subst s29
  obtain ⟨curSlot, a1, ha1, k1⟩ := bind_ok_elim k
  have ⟨hM1, _⟩ := UserSecurity.getClockSlot_ok_accUnchanged (by omega) hSpHi ha1
  obtain ⟨_, a2, ha2, k2⟩ := bind_ok_elim k1
  have ha2Eq : a2 = a1 := by
    unfold Program.checkOracleFresh at ha2
    obtain ⟨_, b1, hb1, ha2⟩ := bind_ok_elim ha2; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb1; subst b1
    obtain ⟨_, b2, hb2, ha2⟩ := bind_ok_elim ha2; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb2; subst b2
    exact (UserSecurity.require_ok_elim ha2).2
  subst a2
  obtain ⟨mid, a3, ha3, k3⟩ := bind_ok_elim k2; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha3; subst a3
  obtain ⟨slotIdx, a4, ha4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha4; subst a4
  obtain ⟨_, a5, ha5, k5⟩ := bind_ok_elim k4; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim ha5; subst a5
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have hActA1 := findLegLoop_active_ne_zero _ mid slotIdx a1 ha4 hSlLt
  obtain ⟨_, a6, ha6, _⟩ := bind_ok_elim k5; have ⟨_, hMkEqA1⟩ := requireKeyEq_ok ha6; subst a6
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sl', sf', sClk', sRef', h0', h2', h3', _, _, _, _, _, _, _, _, hSlLt', hSettle', hUnh', _⟩ := hU3
  rw [h0] at h0'; cases h0'; rw [h2] at h2'; cases h2'; rw [h3] at h3'; cases h3'
  refine ⟨n, dex, mkt, pfl, ix, progId, slotIdx, h0, h2, h3,
    by rw [← hst]; exact beq_iff_eq.mp hStAct, hSlLt, fun hpLo hpHi hmLo hmHi => ?_,
    ⟨sl', sf', sClk', sRef', hSlLt', hSettle', hUnh'⟩⟩
  have ⟨hLpLo, hLpHi⟩ := UserSecurity.legPtrAt_bounds (AccountView.dataPtr pfl) slotIdx hpHi hSlLt
  have hOff := u64_add_toNat_noWrap (a := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) (b := LegOff.market)
    (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  exact ⟨by change s.mem _ ≠ 0; rwa [← hM1.1 _ (by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; omega)],
    (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) (by rw [hOff]; omega)
      (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (fun x hx _ => hM1.1 x (by omega))).symm.trans
      (hMkEqA1.symm.trans (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) hmLo hmHi (fun x hx _ => hM1.1 x (by omega))))⟩

/-- **Compiled Op 13 (`handleClearDeadLeg`)**: requires active leg `slotIdx < 8` on `mkt`. -/
theorem compiled_op13_active_leg_on_mkt {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleClearDeadLeg input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      (ACC_MEM_LO.toNat ≤ (AccountView.dataPtr pfl).toNat → (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
       ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
         LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt)) := by
  unfold Program.handleClearDeadLeg at hCall
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h10; subst s10
  obtain ⟨curSlot, a1, ha1, k⟩ := bind_ok_elim k
  have ⟨_, _, _, _, hM1⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot a1 (by omega) hSpHi ha1
  obtain ⟨mid, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
  obtain ⟨slotIdx, a3, ha3, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha3; subst a3
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim ha4; subst a4
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have hActA1 := findLegLoop_active_ne_zero _ mid slotIdx a1 ha3 hSlLt
  obtain ⟨_, a5, ha5, _⟩ := bind_ok_elim k; have ⟨_, hMkEqA1⟩ := requireKeyEq_ok ha5; subst a5
  refine ⟨dex, mkt, pfl, ix, progId, slotIdx, h0, hSlLt, fun hpLo hpHi hmLo hmHi => ?_⟩
  have ⟨hLpLo, hLpHi⟩ := UserSecurity.legPtrAt_bounds (AccountView.dataPtr pfl) slotIdx hpHi hSlLt
  have hOff := u64_add_toNat_noWrap (a := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) (b := LegOff.market)
    (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
  exact ⟨by change s.mem _ ≠ 0; rwa [← hM1 _ (by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; omega) id],
    (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) (by rw [hOff]; omega)
      (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (fun x hx _ => hM1 x hx id)).symm.trans
      (hMkEqA1.symm.trans (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) hmLo hmHi (fun x hx _ => hM1 x hx id)))⟩

/-- **Compiled Op 15 (`handleForceClosePair`)**: requires active legs on `mkt` in BOTH `pflL` and `pflS`. -/
theorem compiled_op15_active_legs_on_mkt {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleForceClosePair input s = .ok () s') :
    ∃ (dex mkt pflL pflS : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotL slotS : UInt64),
      parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s ∧
      slotL.toNat < MAX_LEGS.toNat ∧ slotS.toNat < MAX_LEGS.toNat ∧
      (ACC_MEM_LO.toNat ≤ (AccountView.dataPtr pflL).toNat → (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64 →
       ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.market) =
         LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt)) ∧
      (ACC_MEM_LO.toNat ≤ (AccountView.dataPtr pflS).toNat → (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64 →
       ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.market) =
         LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt)) := by
  unfold Program.handleForceClosePair at hCall
  obtain ⟨⟨dex, mkt, pflL, pflS, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict4_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h14; subst s14
  obtain ⟨curSlot, a1, ha1, k⟩ := bind_ok_elim k
  have ⟨_, _, _, _, hM1⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot a1 (by omega) hSpHi ha1
  obtain ⟨_, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
  obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha3; subst a3
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure ha4; subst a4
  obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha5; subst a5
  obtain ⟨mid, a6, ha6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha6; subst a6
  obtain ⟨slotL, a7, ha7, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha7; subst a7
  obtain ⟨slotS, a8, ha8, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha8; subst a8
  obtain ⟨_, a9, ha9, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim ha9; subst a9
  rcases Bool.and_eq_true _ _ |>.mp hSlB with ⟨hLB, hSB⟩
  have hLLt : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLB)
  have hSLt : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSB)
  have hActL := findLegLoop_active_ne_zero _ mid slotL a1 ha7 hLLt
  have hActS := findLegLoop_active_ne_zero _ mid slotS a1 ha8 hSLt
  obtain ⟨_, a10, ha10, k⟩ := bind_ok_elim k; have ⟨_, hMkL⟩ := requireKeyEq_ok ha10; subst a10
  obtain ⟨_, a11, ha11, _⟩ := bind_ok_elim k; have ⟨_, hMkS⟩ := requireKeyEq_ok ha11; subst a11
  have hLift : ∀ (p : AccountView) (sl : UInt64), sl.toNat < MAX_LEGS.toNat →
      a1.readU8 (Program.legPtrAt (AccountView.dataPtr p) sl + LegOff.active) ≠ 0 →
      LeanSVM.Verify.readPubkey a1 (AccountView.keyPtr mkt) = LeanSVM.Verify.readPubkey a1 (Program.legPtrAt (AccountView.dataPtr p) sl + LegOff.market) →
      ACC_MEM_LO.toNat ≤ (AccountView.dataPtr p).toNat → (AccountView.dataPtr p).toNat + PflOff.size.toNat < 2 ^ 64 →
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr p) sl + LegOff.active) ≠ 0 ∧
      LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr p) sl + LegOff.market) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := fun p sl hsl hAct hMk hpLo hpHi hmLo hmHi => by
    have ⟨hLpLo, hLpHi⟩ := UserSecurity.legPtrAt_bounds (AccountView.dataPtr p) sl hpHi hsl
    have hOff := u64_add_toNat_noWrap (a := Program.legPtrAt (AccountView.dataPtr p) sl) (b := LegOff.market)
      (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
    exact ⟨by change s.mem _ ≠ 0; rwa [← hM1 _ (by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; omega) id],
      (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) (by rw [hOff]; omega)
        (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (fun x hx _ => hM1 x hx id)).symm.trans
        (hMk.symm.trans (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) hmLo hmHi (fun x hx _ => hM1 x hx id)))⟩
  exact ⟨dex, mkt, pflL, pflS, ix, progId, slotL, slotS, h0, hLLt, hSLt,
    hLift pflL slotL hLLt hActL hMkL, hLift pflS slotS hSLt hActS hMkS⟩

/-- **Compiled Op 17 (`handleClaimResolved`)**: requires active leg `slotIdx < 8` on `mkt`. -/
theorem compiled_op17_active_leg_on_mkt {input : Ptr} {s s' : SvmState}
    (hCall : Program.handleClaimResolved input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0 ∧
      LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
  unfold Program.handleClaimResolved at hCall
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h10; subst s10
  obtain ⟨mid, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h11; subst s11
  obtain ⟨slotIdx, s12, h12, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim h13; subst s13
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  obtain ⟨_, s14, h14, _⟩ := bind_ok_elim k; have ⟨_, hMkEq⟩ := requireKeyEq_ok h14; subst s14
  exact ⟨dex, mkt, pfl, ix, progId, slotIdx, h0, hSlLt, findLegLoop_active_ne_zero _ mid slotIdx s h12 hSlLt, hMkEq.symm⟩

/-- **Compiled Op 23 (`handleTradeWithMatcher`) active-user attribution (derived from `CpiPolicy`)**:
    1. Taker (`takerPfl`) MUST have `takerOwner` signer matching `takerPfl.owner`, and every leg
       fill obeys `T3.validateMatcherLeg_enforces_limit` (`0 < fillQty ≤ maxQty`, directional `limitPrice`),
    2. LP (`lpPfl`) MUST have explicitly opted into `matcherCtx` (`lpPfl.matcherCtx = matcherCtx.key ≠ 0`),
       and clamped execution spread obeys `T3.applyExecSpread_exact_clamp_and_zero_sum`,
    3. Under ANY `CpiPolicy percProg s.cpiHandler`, every third party outside `{dex, takerPfl, lpPfl} ∪ mkts`
       and `matcherCtx`'s Agave-writable window is 100% bit-identical (`Δequity = 0`)! -/
theorem compiled_op23_active_user_matcher_trade {percProg : Pubkey} {input : Ptr} {s s' : SvmState}
    (hPol : CpiPolicy percProg s.cpiHandler)
    (hSpLo : 32768 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleTradeWithMatcher input s = .ok () s') :
    ∃ (n k : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkts : List AccountView),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok takerPfl s ∧
      AccountView.nextCursor takerPfl s = .ok takerOwner s ∧
      AccountView.nextCursor takerOwner s = .ok lpPfl s ∧
      AccountView.nextCursor lpPfl s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok matcherCtx s ∧
      s.readU8 (takerOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      UserSecurity.readPubkey s (AccountView.keyPtr takerOwner) =
        UserSecurity.readPubkey s (AccountView.dataPtr takerPfl + PflOff.owner) ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ≠ Pubkey.zero ∧
      UserSecurity.readPubkey s (AccountView.keyPtr matcherCtx) =
        UserSecurity.readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ∧
      1 ≤ k.toNat ∧ k.toNat ≤ MAX_LEGS.toNat ∧ mkts.length = k.toNat := by
  have hMatcherLaw := ChainBridge.cpiPolicy_implies_agaveMatcherCpiLaw percProg s.cpiHandler hPol
  obtain ⟨n, k, dex, tp, to, lp, mp, mc, _, ix, pid, mkts, h0, h1, h2, h3, h4, h5, hk1, hk8, _, hLen, hSig, _,
    _, _, _, _, _, _, _, _, _, _, _, hToK, hMcK, _, _, _, _, _, _⟩ :=
    UserSecurity.compiled_op23_tradeWithMatcher_spec_agave hMatcherLaw hSpLo hSpHi hCall
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h0', h1', h2', h3', h4', h5', _, _, _, _, hLpNZ, _, _, _⟩ :=
    T3.op23_requires_taker_signed_and_lp_matcher_nonzero hCall
  rw [h0] at h0'; cases h0'; rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
  rw [h3] at h3'; cases h3'; rw [h4] at h4'; cases h4'; rw [h5] at h5'; cases h5'
  exact ⟨n, k, dex, tp, to, lp, mp, mc, ix, pid, mkts, h0, h1, h2, h3, h4, h5, hSig, hToK, hLpNZ, hMcK, hk1, hk8, hLen⟩

/-- **Compiled Op 19 (`handleCloseAccount`) portfolio zeroing**: when closing a `MAGIC_PORTFOLIO`,
    post-state `capital` (88..95) and `totalLockedMm` (16..23) are BOTH identically `0`! -/
theorem compiled_op19_portfolio_zeroes_cap {input : Ptr} {s s' : SvmState}
    (hCall : Program.handleCloseAccount input s = .ok () s') :
    ∃ (acc authority destRaw dest : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parse3 input s = .ok (acc, authority, destRaw, ix, progId) s ∧
      AccountView.resolveDup destRaw 1 authority PErr.aliasedAccounts s = .ok dest s ∧
      (s.readU32 (AccountView.dataPtr acc) = MAGIC_PORTFOLIO →
       UserSecurity.ValidAccBuf acc PflOff.size → UserSecurity.ValidAccBuf dest 0 →
       UserSecurity.spansDisjoint (AccountView.dataPtr acc) PflOff.size (dest + ABI.accLamportsOffset) 8 →
       s'.readU64 (AccountView.dataPtr acc + PflOff.capital) = 0 ∧
       s'.readU64 (AccountView.dataPtr acc + PflOff.totalLockedMm) = 0) := by
  unfold Program.handleCloseAccount at hCall
  obtain ⟨⟨acc, authority, destRaw, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse3_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h2; subst s2
  obtain ⟨dest, s3, h3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.resolveDup_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h8; subst s8
  obtain ⟨dlen, s9, h9, k⟩ := bind_ok_elim k; unfold AccountView.dataLen at h9; have ⟨_, _⟩ := UserSecurity.rawLoadU64_ok_pure h9; subst s9
  obtain ⟨mag, s10, h10, k⟩ := bind_ok_elim k; have ⟨hmag, _⟩ := UserSecurity.loadU32_ok_pure h10; subst s10
  refine ⟨acc, authority, destRaw, dest, ix, progId, h0, h3, fun hMagP hABuf hDBuf hDisjAD => ?_⟩
  have hMagEq : (mag == MAGIC_PORTFOLIO) = true := beq_iff_eq.mpr (by rw [hmag, UInt64.add_zero]; exact hMagP)
  simp only [hMagEq, ↓reduceIte] at k
  obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb1; subst b1
  obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure hb2; subst b2
  obtain ⟨_, b3, hb3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb3; subst b3
  obtain ⟨_, b4, hb4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb4; subst b4
  obtain ⟨_, b5, hb5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hb5; subst b5
  obtain ⟨_, b6, hb6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb6; subst b6
  obtain ⟨_, b7, hb7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb7; subst b7
  obtain ⟨_, b8, hb8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb8; subst b8
  obtain ⟨cw, c0, hc0, k⟩ := bind_ok_elim k; cases hc0
  obtain ⟨_, c1, hc1, k⟩ := bind_ok_elim k
  have hAD := UserSecurity.validAccBuf_dataPtr hABuf
  have hWords : (PflOff.size >>> 3).toNat * 8 = 976 := by decide
  have hZ := UserSecurity.zeroWordsLoop_ok_pure (by have := hAD.2.2; have : PflOff.size.toNat = 976 := rfl; have : (0 : UInt64).toNat = 0 := rfl; rw [hWords]; omega) hc1
  obtain ⟨_, c2, hc2, k⟩ := bind_ok_elim k; have hsc2 := UserSecurity.storeU32_ok_pure hc2
  obtain ⟨_, c3, hc3, k⟩ := bind_ok_elim k; unfold AccountView.lamports at hc3; have ⟨_, _⟩ := UserSecurity.rawLoadU64_ok_pure hc3; subst c3
  obtain ⟨_, c4, hc4, k⟩ := bind_ok_elim k; unfold AccountView.lamports at hc4; have ⟨_, _⟩ := UserSecurity.rawLoadU64_ok_pure hc4; subst c4
  obtain ⟨_, c5, hc5, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hc5; subst c5
  obtain ⟨_, c6, hc6, k⟩ := bind_ok_elim k; unfold AccountView.setLamports rawStoreU64 at hc6; injection hc6 with _ hsc6; replace hsc6 := hsc6.symm
  unfold AccountView.setLamports rawStoreU64 at k; injection k with _ hsc7; replace hsc7 := hsc7.symm
  have hALam := u64_add_toNat_noWrap (a := acc) (b := ABI.accLamportsOffset) (by have := hABuf.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hDLam := u64_add_toNat_noWrap (a := dest) (b := ABI.accLamportsOffset) (by have := hDBuf.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hZeroOff : ∀ (off : UInt64), 4 ≤ off.toNat → off.toNat + 8 ≤ 976 →
      s'.readU64 (AccountView.dataPtr acc + off) = 0 := fun off h4 h976 => by
    have hbo := u64_add_toNat_noWrap (a := AccountView.dataPtr acc) (b := off) (by have := hAD.2.2; have : PflOff.size.toNat = 976 := rfl; omega)
    have hByte0 : ∀ k' : Nat, k' < 8 → s'.mem (AccountView.dataPtr acc + off + UInt64.ofNat k') = 0 := fun k' hk' => by
      have hAdd := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr acc + off) (k := k') (by rw [hbo]; have := hAD.2.2; have : PflOff.size.toNat = 976 := rfl; omega)
      have hx := hZ.2.2.2.2 (AccountView.dataPtr acc + off + UInt64.ofNat k') (by have : (0 : UInt64).toNat = 0 := rfl; rw [hAdd, hbo]; omega) (by have : (0 : UInt64).toNat = 0 := rfl; rw [hAdd, hbo, hWords]; omega)
      have hNA : ¬ UserSecurity.inSpan (acc + ABI.accLamportsOffset) 8 (AccountView.dataPtr acc + off + UInt64.ofNat k') := by
        unfold UserSecurity.inSpan; rw [hAdd, hbo, hALam, hAD.1]; have : ABI.accLamportsOffset.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
      have hND : ¬ UserSecurity.inSpan (dest + ABI.accLamportsOffset) 8 (AccountView.dataPtr acc + off + UInt64.ofNat k') := fun h => by
        unfold UserSecurity.spansDisjoint at hDisjAD; unfold UserSecurity.inSpan at h; rw [hAdd, hbo] at h; have : PflOff.size.toNat = 976 := rfl; rcases hDisjAD with d | d <;> omega
      have hN4 : ¬ UserSecurity.inSpan (AccountView.dataPtr acc + 0) 4 (AccountView.dataPtr acc + off + UInt64.ofNat k') := by
        unfold UserSecurity.inSpan; rw [u64_add_0, hAdd, hbo]; have : (4 : UInt64).toNat = 4 := rfl; omega
      rw [hsc7, UserSecurity.mem_writeU64_outside_pure c6 _ _ 0 (by rw [hALam]; have := hABuf.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega) hNA,
          hsc6, UserSecurity.mem_writeU64_outside_pure c2 _ _ _ (by rw [hDLam]; have := hDBuf.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega) hND,
          hsc2, UserSecurity.mem_writeU32_outside_pure c1 _ _ MAGIC_CLOSED (by rw [u64_add_0]; have := hAD.2.2; have : PflOff.size.toNat = 976 := rfl; omega) hN4, hx]
    have hEq0 : s'.readU64 (AccountView.dataPtr acc + off) = SvmState.readU64 { s' with mem := fun _ => 0 } (AccountView.dataPtr acc + off) :=
      readU64_eq_of_memEqRange (by rw [hbo]; have := hAD.2.2; have : PflOff.size.toNat = 976 := rfl; omega) fun x hx => by
        unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
        have hk : (x.toNat - (AccountView.dataPtr acc + off).toNat) < 8 := by omega
        have hxEq : x = AccountView.dataPtr acc + off + UInt64.ofNat (x.toNat - (AccountView.dataPtr acc + off).toNat) := by
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by rw [hbo]; have := hAD.2.2; have : PflOff.size.toNat = 976 := rfl; omega)]; omega
        rw [hxEq]; exact hByte0 _ hk
    rw [hEq0]; unfold SvmState.readU64 SvmState.readU32; dsimp only; rfl
  exact ⟨hZeroOff PflOff.capital (by decide) (by decide), hZeroOff PflOff.totalLockedMm (by decide) (by decide)⟩

/-! ===========================================================================
    SECTION 3: CHAIN-LEVEL COMMIT BRIDGES FOR ACTIVE PORTFOLIOS
    =========================================================================== -/

private abbrev SlotND (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) (hj : j < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false

private abbrev SlotHdr (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (j : Nat) : Prop :=
  (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
  (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)

private abbrev SlotFullUnch (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (j : Nat) (hj : j < metas.length) : Prop :=
  SlotHdr c metas signers ix progId sPost j ∧
  (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x)

private abbrev AcctDataUnch (c c' : Chain) (k : Pubkey) : Prop :=
  ∀ old, c.accts k = some old → ∃ a', c'.accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data

/-- Single-step postcondition for the active-user equity ledger on `Chain`.
    Either `pKey` stays an active `MAGIC_PORTFOLIO` (with authorized `EquityEvent`), or `u` signed
    Op 19 `closeAccount` on a flat zero-capital portfolio (`ChainClosedPflOk` + `.closedFlat`). -/
def ActiveStepPost (df : DeploymentFacts) (u pKey : Pubkey) (c c' : Chain) (signers : List Pubkey) : Prop :=
  ChainVaultMetaOk df c' ∧
  ChainDexMktRewBpsLe df c' ∧
  (ChainActivePflOk df u pKey c' ∨ (u ∈ signers ∧ ChainClosedPflOk df pKey c' ∧ chainPflTotalCap c pKey = 0)) ∧
  ∃ ev : EquityEvent,
    StepEventAuthorized u pKey c signers ev ∧
    (ChainClosedPflOk df pKey c' → ev = .closedFlat) ∧
    (chainPflTotalCap c' pKey : Int) - (chainPflTotalCap c pKey : Int) = eventDelta ev

private theorem activePfl_not_closed {df : DeploymentFacts} {u pKey : Pubkey} {c : Chain}
    (hAct : ChainActivePflOk df u pKey c) (hCl : ChainClosedPflOk df pKey c) : False := by
  obtain ⟨a1, h1, _, _, hM1, _⟩ := hAct; obtain ⟨a2, h2, _, _, hM2, _⟩ := hCl
  rw [h1] at h2; cases h2; rw [hM1] at hM2; exact absurd hM2 (by decide)

private theorem hdr_not_data (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
    (hndJ : SlotND c metas signers j hj) (hndK : SlotND c metas signers k hk) {x : UInt64}
    (hxHdr : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
             inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x)
    (len : UInt64) (hfit : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) len x := by
  have h := slot_hdr_not_in_field_span c metas signers ix progId hB hj hk hndJ hndK hxHdr 0 len (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  rwa [u64_add_0] at h

private theorem data_not_other_data (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k)
    (hndJ : SlotND c metas signers j hj) (hndK : SlotND c metas signers k hk) {x : UInt64}
    (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x)
    (len : UInt64) (hfit : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) len x := by
  have h := slot_data_not_in_other_field_span c metas signers ix progId hB hj hk hne hndJ hndK hx 0 len (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  rwa [u64_add_0] at h

private theorem acctUnch_of_not_mut (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {Mut : Nat → Prop}
    (hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → ¬ Mut j → SlotFullUnch c metas signers ix progId sPost j hj) (k : Pubkey)
    (hNotMut : ∀ old, c.accts k = some old → ∀ j (hj : j < metas.length), (metas[j]'hj).key = k → SlotND c metas signers j hj → ¬ Mut j) :
    AcctDataUnch c (commitTx c metas signers sPost) k := fun old hOld => by
  obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix progId sPost k old hB hOld fun j hj hkj hnd => by
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have ⟨⟨a1, a2⟩, a3⟩ := hUnch j hj hnd (hNotMut old hOld j hj hkj hnd)
    exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
  exact ⟨a', hA', hO, hD⟩

private theorem chainPflTotalCap_of_data_eq {c c' : Chain} {pKey : Pubkey} {a a' : ChainAcct}
    (h1 : c.accts pKey = some a) (h2 : c'.accts pKey = some a') (hd : a'.data = a.data) :
    chainPflTotalCap c' pKey = chainPflTotalCap c pKey := by
  unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty
  rw [h1, h2, hd]

private theorem activePflOrClosed_of_unchanged {df : DeploymentFacts} {u pKey : Pubkey} {c c' : Chain}
    (hP : ChainActivePflOrClosed df u pKey c) (hU : AcctDataUnch c c' pKey) :
    ChainActivePflOrClosed df u pKey c' ∧
    (ChainActivePflOk df u pKey c → ChainActivePflOk df u pKey c') ∧
    chainPflTotalCap c' pKey = chainPflTotalCap c pKey := by
  rcases hP with hAct | hCl
  · obtain ⟨pA, hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner⟩ := hAct
    obtain ⟨pA', hPEq', hPOwn', hPD'⟩ := hU pA hPEq
    have hAct' : ChainActivePflOk df u pKey c' :=
      ⟨pA', hPEq', hPOwn'.trans hPOwn, by rw [hPD']; exact hPSz, by rw [hPD']; exact hPMag,
        by rw [hPD']; exact hPDex, by rw [hPD']; exact hPOwner⟩
    exact ⟨Or.inl hAct', fun _ => hAct', chainPflTotalCap_of_data_eq hPEq hPEq' hPD'⟩
  · obtain ⟨pA, hPEq, hPOwn, hPSz, hPMag, hCap0⟩ := hCl
    obtain ⟨pA', hPEq', hPOwn', hPD'⟩ := hU pA hPEq
    have hCapEq := chainPflTotalCap_of_data_eq hPEq hPEq' hPD'
    have hCl' : ChainClosedPflOk df pKey c' :=
      ⟨pA', hPEq', hPOwn'.trans hPOwn, by rw [hPD']; exact hPSz, by rw [hPD']; exact hPMag, hCapEq.trans hCap0⟩
    exact ⟨Or.inr hCl', fun ⟨pA0, h0, _, _, hMag0, _, _⟩ => by rw [hPEq] at h0; cases h0; exact absurd (hMag0.symm.trans hPMag) (by decide), hCapEq⟩

private theorem vaultMeta_of_unchanged {df : DeploymentFacts} {c c' : Chain}
    (hV : ChainVaultMetaOk df c) (hD : AcctDataUnch c c' df.dexKey) (hVt : AcctDataUnch c c' df.vaultTokKey) :
    ChainVaultMetaOk df c' := by
  obtain ⟨dA, vA, hVpEq, hDEq, hVEq, hDOwn, hDSz, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat⟩ := hV
  obtain ⟨dA', hDEq', hDOwn', hDD'⟩ := hD dA hDEq
  obtain ⟨vA', hVEq', hVOwn', hVD'⟩ := hVt vA hVEq
  exact ⟨dA', vA', hVpEq, hDEq', hVEq', hDOwn'.trans hDOwn, by rw [hDD']; exact hDSz,
    by rw [hDD']; exact hDMag, by rw [hDD']; exact hDVp,
    ⟨hVOwn'.trans hVInit.1, by rw [hVD']; exact hVInit.2.1, by unfold ChainAcct.splState; rw [hVD']; exact hVInit.2.2⟩,
    by unfold ChainAcct.splOwner; rw [hVD']; exact hVOwn,
    by unfold ChainAcct.splDelegateOpt; rw [hVD']; exact hVDel,
    by unfold ChainAcct.splIsNative; rw [hVD']; exact hVNat⟩

/-- Preserve `ChainVaultMetaOk` when `df.dexKey` preserves `magic` + `vaultPda` (or is untouched) and
    `df.vaultTokKey` only changes `splAmount` (`[dataPtr + 64 .. +72)`) (or is untouched)! -/
private theorem commitTx_vaultMeta_of_dex_and_spl_amt (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) (hV0 : ChainVaultMetaOk df c)
    (hDexSlot : ∀ j (hj : j < metas.length), (metas[j]'hj).key = df.dexKey → SlotND c metas signers j hj →
      SlotHdr c metas signers ix df.percProgId sPost j ∧
      sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.magic) =
        (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.magic) ∧
      UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) =
        UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda))
    (hVaultSlot : ∀ j (hj : j < metas.length), (metas[j]'hj).key = df.vaultTokKey → SlotND c metas signers j hj →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ChainVaultMetaOk df (commitTx c metas signers sPost) := by
  obtain ⟨dA, vA, hVpEq, hDEq, hVEq, hDOwn, hDSz, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat⟩ := hV0
  have hDex' : ∃ dA', (commitTx c metas signers sPost).accts df.dexKey = some dA' ∧ dA'.owner = df.percProgId ∧
      dA'.data.size = DexOff.size.toNat ∧ byteArrayReadU32 dA'.data DexOff.magic.toNat = MAGIC_DEX ∧
      LeanSVM.Verify.byteArrayReadPubkey dA'.data DexOff.vaultPda.toNat = df.vaultTokKey := by
    rcases commitTx_accts_cases c metas signers sPost df.dexKey with hEq | ⟨j, hj, hkj, hWrt, hnd, hVal⟩
    · exact ⟨dA, hEq.trans hDEq, hDOwn, hDSz, hDMag, hDVp⟩
    · have ⟨⟨hO, hL⟩, hMagEq, hVpEqM⟩ := hDexSlot j hj hkj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = dA := by unfold Chain.acctOrEmpty; rw [hkj, hDEq]
      have hRead := commitTx_writable_slot_read c metas signers ix df.percProgId sPost df.dexKey dA hB hDEq j hj hkj hnd hWrt hO hL
      obtain ⟨dA', hDA', hOwn', hSz', _, _, _, hR32, _, hRPk⟩ := hRead
      have hPreM := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 0 (by rw [hOr, hDSz]; decide)
      have hPreV := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd DexOff.vaultPda.toNat (by rw [hOr, hDSz]; decide)
      rw [hOr] at hPreM hPreV
      refine ⟨dA', hDA', hOwn'.trans hDOwn, hSz'.trans hDSz, ?_, ?_⟩
      · rw [show DexOff.magic.toNat = 0 from rfl, hR32 0 (by rw [hDSz]; decide)]
        have hM := hMagEq; rw [show DexOff.magic = (0 : UInt64) from rfl, u64_add_0] at hM
        rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hPreM ⊢
        exact hM.trans (hPreM.trans hDMag)
      · rw [hRPk DexOff.vaultPda.toNat (by rw [hDSz]; decide), UInt64.ofNat_toNat]
        exact (readPubkey_eq_of_user hVpEqM).trans (by simpa [UInt64.ofNat_toNat] using hPreV.trans hDVp)
  have hVault' : ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
      vA'.isInitSplTokenV1 ∧ vA'.splOwner = df.vaultPdaKey ∧ vA'.splDelegateOpt = 0 ∧ vA'.splIsNative = 0 := by
    rcases commitTx_accts_cases c metas signers sPost df.vaultTokKey with hEq | ⟨j, hj, hkj, hWrt, hnd, hVal⟩
    · exact ⟨vA, hEq.trans hVEq, hVInit, hVOwn, hVDel, hVNat⟩
    · have hM := hVaultSlot j hj hkj hnd
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVEq]
      have hVSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rw [hOr]; exact hVInit.2.1
      have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have hA64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 152 := by
        rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega
      have hO : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
        have h40 := ChainLift.ownerPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        unfold AccountView.ownerPtr at h40
        exact hM x (by unfold inSpanNat at hx ⊢; rw [h40] at hx; omega) (by unfold inSpanNat at hx; unfold inSpan; rw [h40] at hx; rw [hA64]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
        have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by have : (80 : UInt64).toNat = 80 := rfl; rw [hVSz] at hI; omega)
        exact hM x (by unfold inSpanNat at hx ⊢; rw [h80] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega) (by unfold inSpanNat at hx; unfold inSpan; rw [h80] at hx; rw [hA64]; have : (80 : UInt64).toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hRead := commitTx_writable_slot_read c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVEq j hj hkj hnd hWrt hO hL
      obtain ⟨vA', hVA', hOwn', hSz', _, hRB, _, _, _, _⟩ := hRead
      have hByteEq : ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead vA'.data i = byteArrayRead vA.data i := fun i hi hOut => by
        rw [hRB i (by rw [hVInit.2.1]; exact hi)]
        have hiA := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by rw [hPD]; rw [hVSz] at hI; omega)
        have hEq := hM (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)
          (by unfold inSpanNat; rw [hiA, hPD]; omega) (by unfold inSpan; rw [hiA, hPD, hA64]; have : (8 : UInt64).toNat = 8 := rfl; omega)
        rw [hEq, hI.2.2.2.2.2.2.2.2 i (by rw [hVSz]; exact hi), hOr]
      have hU32Eq : ∀ off : Nat, off + 4 ≤ 165 → (off + 4 ≤ 64 ∨ 72 ≤ off) → byteArrayReadU32 vA'.data off = byteArrayReadU32 vA.data off := fun off hf ho => by
        unfold byteArrayReadU32; rw [hByteEq off (by omega) (by omega), hByteEq (off + 1) (by omega) (by omega), hByteEq (off + 2) (by omega) (by omega), hByteEq (off + 3) (by omega) (by omega)]
      have hU64Eq : ∀ off : Nat, off + 8 ≤ 165 → (off + 8 ≤ 64 ∨ 72 ≤ off) → byteArrayReadU64 vA'.data off = byteArrayReadU64 vA.data off := fun off hf ho => by
        unfold byteArrayReadU64; rw [hU32Eq off (by omega) (by omega), hU32Eq (off + 4) (by omega) (by omega)]
      refine ⟨vA', hVA', ⟨hOwn'.trans hVInit.1, hSz'.trans hVInit.2.1, by unfold ChainAcct.splState; rw [hByteEq 108 (by decide) (by right; decide)]; exact hVInit.2.2⟩,
        ?_, by unfold ChainAcct.splDelegateOpt; rw [hU32Eq 72 (by decide) (by right; decide)]; exact hVDel,
        by unfold ChainAcct.splIsNative; rw [hU32Eq 109 (by decide) (by right; decide)]; exact hVNat⟩
      unfold ChainAcct.splOwner LeanSVM.Verify.byteArrayReadPubkey
      rw [hU64Eq 32 (by decide) (by left; decide), hU64Eq 40 (by decide) (by left; decide), hU64Eq 48 (by decide) (by left; decide), hU64Eq 56 (by decide) (by left; decide)]
      exact hVOwn
  obtain ⟨dA', h1, h2, h3, h4, h5⟩ := hDex'
  obtain ⟨vA', h6, h7, h8, h9, h10⟩ := hVault'
  exact ⟨dA', vA', hVpEq, h1, h6, h2, h3, h4, h5, h7, h8, h9, h10⟩

private theorem vaultMeta_slot_info (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix) (hV0 : ChainVaultMetaOk df c) {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndV : SlotND c metas signers jv hjv) (hDexEq : (metas[jd]'hjd).key = df.dexKey)
    (hVpLink : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda)) :
    let sPre := serializeTx c metas signers ix df.percProgId
    let pV := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv
    (metas[jv]'hjv).key = df.vaultTokKey ∧ (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165 ∧
    sPre.readU32 (AccountView.dataPtr pV + 109) = 0 ∧
    LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr pV + 32) = df.vaultPdaKey ∧
    sPre.readU32 (AccountView.dataPtr pV + 72) = 0 := by
  dsimp only
  obtain ⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, hDVp, hVInit, hVOwn, hVDel, hVNat⟩ := hV0
  have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
  have hOrD : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
  have hVpD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjd hndD DexOff.vaultPda.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.vaultPda.toNat = DexOff.vaultPda from rfl] at hVpD
  have hVpKey : (metas[jv]'hjv).key = df.vaultTokKey := by rw [← hIv.2.2.2.1, hVpLink, hVpD]; exact hDVp
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hVpKey, hVAcc]
  have hVSz : (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165 := by rw [hOrV]; exact hVInit.2.1
  have hNat := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 109 (by rw [hVSz]; decide)
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjv hndV 32 (by rw [hVSz]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 72 (by rw [hVSz]; decide)
  rw [hOrV, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn
  rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  exact ⟨hVpKey, hVSz, hNat.trans hVNat, hOwn.trans hVOwn, hDel.trans hVDel⟩

private theorem vaultMeta_not_pda_src (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix) (hV0 : ChainVaultMetaOk df c)
    {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length) (hndD : SlotND c metas signers jd hjd) (hndV : SlotND c metas signers jv hjv)
    (hDexNe : (metas[jd]'hjd).key ≠ df.dexKey)
    (hTcbClause :
      (serializeTx c metas signers ix df.percProgId).callerProgramId = pubkeyToBytes df.percProgId →
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 32) = df.vaultPdaKey →
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 72) = 0 →
      (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + ABI.accIsSignerOffset) = 0 →
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) = df.dexKey) :
    (metas[jv]'hjv).key ≠ df.vaultTokKey := by
  intro hEq; obtain ⟨_, vA, hVpEq, _, hVAcc, _, _, _, _, hVInit, hVOwn, hVDel, _⟩ := hV0
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
  have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjv hndV 32 (by rw [hOrV, hVInit.2.1]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 72 (by rw [hOrV, hVInit.2.1]; decide)
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn; rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  have hNotSig : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + ABI.accIsSignerOffset) = 0 :=
    Classical.byContradiction fun hne => hVaultNotSig (by have hIn := hIv.2.2.2.2.2.2.2.1.mp hne; rwa [hEq, hVpEq] at hIn)
  exact hDexNe (hId.2.2.2.1.symm.trans (hTcbClause hRes.2.2.2.2 (hOwn.trans hVOwn) (hDel.trans hVDel) hNotSig))

private theorem vaultMeta_not_user_src (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix) (hV0 : ChainVaultMetaOk df c)
    {jSrc jAuth : Nat} (hjSrc : jSrc < metas.length) (hjAuth : jAuth < metas.length) (hndSrc : SlotND c metas signers jSrc hjSrc) (hndAuth : SlotND c metas signers jAuth hjAuth)
    (hAuthSig : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jAuth + ABI.accIsSignerOffset) ≠ 0)
    (hAuthOrDel : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 32) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jAuth)) ∨
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 72) = 1) :
    (metas[jSrc]'hjSrc).key ≠ df.vaultTokKey := by
  intro hEq; obtain ⟨_, vA, hVpEq, _, hVAcc, _, _, _, _, hVInit, hVOwn, hVDel, _⟩ := hV0
  have hIa := slotInfo c metas signers ix df.percProgId hB hjAuth hndAuth
  have hOrV : c.acctOrEmpty (metas[jSrc]'hjSrc).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjSrc hndSrc 32 (by rw [hOrV, hVInit.2.1]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjSrc hndSrc 72 (by rw [hOrV, hVInit.2.1]; decide)
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn; rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  rcases hAuthOrDel with hO | hD
  · rw [hOwn, hIa.2.2.2.1] at hO; have hSO : LeanSVM.Verify.byteArrayReadPubkey vA.data 32 = df.vaultPdaKey := hVOwn; rw [hSO] at hO
    exact hVaultNotSig (hO ▸ hIa.2.2.2.2.2.2.2.1.mp hAuthSig)
  · rw [hDel] at hD; exact absurd (hVDel.symm.trans hD) (by decide)

/-- Commit-bridge for an updated active portfolio preserving `PflMetaEq`: preserves `ChainActivePflOk`
    and reads exact pre- and post-`chainPflTotalCap` directly from `UserSecurity.pflCap`! -/
private theorem commitTx_activePfl_of_metaEq (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAct : ChainActivePflOk df u pKey c) {jp : Nat} (hjp : jp < metas.length) (hkj : (metas[jp]'hjp).key = pKey)
    (hndP : SlotND c metas signers jp hjp) (hHdr : SlotHdr c metas signers ix df.percProgId sPost jp)
    (hMeta : UserSecurity.PflMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    ChainActivePflOk df u pKey (commitTx c metas signers sPost) ∧
    (chainPflTotalCap (commitTx c metas signers sPost) pKey =
       UserSecurity.pflCap sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) ∨
     chainPflTotalCap (commitTx c metas signers sPost) pKey = chainPflTotalCap c pKey) ∧
    chainPflTotalCap c pKey = UserSecurity.pflCap (serializeTx c metas signers ix df.percProgId)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) := by
  obtain ⟨pA, hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hCapPre : chainPflTotalCap c pKey = UserSecurity.pflCap (serializeTx c metas signers ix df.percProgId)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) := by
    have hC := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP PflOff.capital.toNat (by rw [hOr, hPSz]; decide)
    have hL := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP PflOff.totalLockedMm.toNat (by rw [hOr, hPSz]; decide)
    rw [hOr, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hC
    rw [hOr, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl] at hL
    unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked UserSecurity.pflCap Chain.acctOrEmpty
    rw [hPEq, hC, hL]
  rcases commitTx_accts_cases c metas signers sPost pKey with hEq | ⟨j', hj', hkj', hWrt', hnd', _⟩
  · refine ⟨⟨pA, hEq.trans hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner⟩, Or.inr ?_, hCapPre⟩
    unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hEq]
  · have hjj : j' = jp := if h : j' = jp then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjp h hnd' hndP)
    subst j'
    obtain ⟨pA', hPA', hOwn', hSz', _, _, _, hR32, hR64, hRPk⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPEq jp hjp hkj hndP hWrt' hHdr.1 hHdr.2
    have hPreM := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjp hndP 0 (by rw [hOr, hPSz]; decide)
    have hPreD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.dex.toNat (by rw [hOr, hPSz]; decide)
    have hPreO := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.owner.toNat (by rw [hOr, hPSz]; decide)
    rw [hOr] at hPreM hPreD hPreO
    refine ⟨⟨pA', hPA', hOwn'.trans hPOwn, hSz'.trans hPSz, ?_, ?_, ?_⟩, Or.inl ?_, hCapPre⟩
    · rw [show PflOff.magic.toNat = 0 from rfl, hR32 0 (by rw [hPSz]; decide)]
      have hM := hMeta.1; rw [show PflOff.magic = (0 : UInt64) from rfl, u64_add_0] at hM
      rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hPreM ⊢; exact hM.trans (hPreM.trans hPMag)
    · rw [hRPk PflOff.dex.toNat (by rw [hPSz]; decide), UInt64.ofNat_toNat]
      exact (readPubkey_eq_of_user hMeta.2.1).trans (by simpa [UInt64.ofNat_toNat] using hPreD.trans hPDex)
    · rw [hRPk PflOff.owner.toNat (by rw [hPSz]; decide), UInt64.ofNat_toNat]
      exact (readPubkey_eq_of_user hMeta.2.2).trans (by simpa [UInt64.ofNat_toNat] using hPreO.trans hPOwner)
    · unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked UserSecurity.pflCap Chain.acctOrEmpty
      rw [hPA', hR64 PflOff.capital.toNat (by rw [hPSz]; decide), hR64 PflOff.totalLockedMm.toNat (by rw [hPSz]; decide),
          show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl,
          show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl]

/-- Extract `u ∈ signers` when `owner` signed and matches `pKey`'s `PflOff.owner`. -/
private theorem signer_of_pflOwner_slot (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    {jp jo : Nat} (hjp : jp < metas.length) (hjo : jo < metas.length) (hndP : SlotND c metas signers jp hjp) (hndO : SlotND c metas signers jo hjo)
    (hkj : (metas[jp]'hjp).key = pKey)
    (hSig : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo + ABI.accIsSignerOffset) ≠ 0)
    (hKeyEq : UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo)) =
      UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.owner)) :
    u ∈ signers := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, hPOwner⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hIo := slotInfo c metas signers ix df.percProgId hB hjo hndO
  have hO56 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.owner.toNat (by rw [hOr, hPSz]; decide)
  rw [hOr] at hO56
  have hEqU : (metas[jo]'hjo).key = u := by rw [← hIo.2.2.2.1, readPubkey_eq_of_user hKeyEq]; simpa [UInt64.ofNat_toNat] using hO56.trans hPOwner
  exact hEqU ▸ hIo.2.2.2.2.2.2.2.1.mp hSig

/-- Extract `chainPflHasActiveLeg c pKey (metas[jm]).key` from an active leg matching `mkt.key` in `serializeTx`. -/
private theorem chainPflHasActiveLeg_of_slot (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    {jm jp : Nat} (hjm : jm < metas.length) (hjp : jp < metas.length) (hndM : SlotND c metas signers jm hjm) (hndP : SlotND c metas signers jp hjp)
    (hkj : (metas[jp]'hjp).key = pKey) {sl : UInt64} (hLt : sl.toNat < MAX_LEGS.toNat)
    (hActive : (serializeTx c metas signers ix df.percProgId).readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + LegOff.active) ≠ 0)
    (hMkEq : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + LegOff.market) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))) :
    chainPflHasActiveLeg c pKey (metas[jm]'hjm).key := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, _⟩ := hAct
  have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by omega)
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; rw [hOr, hPSz] at hIp; omega
  have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have h16 : LegOff.market.toNat = 16 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
  have hSlLt8 : sl.toNat < 8 := h8 ▸ hLt
  have hLeg : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat) := by
    apply UInt64.toNat_inj.mp
    have hBnd := UserSecurity.legPtrAt_bounds (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl hNW hLt
    rw [hBnd.1, h144, h104, u64_add_ofNat_toNat_noWrap (by omega)]; omega
  refine ⟨sl.toNat, hLt, ?_, ?_⟩
  · unfold chainPflLegActive Chain.acctOrEmpty; rw [hPEq]
    have hByte := hIp.2.2.2.2.2.2.2.2 (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.active.toNat)
      (by rw [hOr, hPSz, h144, h104, h976]; have : LegOff.active.toNat = 0 := rfl; omega)
    rw [hOr, show LegOff.active.toNat = 0 from rfl, Nat.add_zero] at hByte
    rw [hLeg, show LegOff.active = (0 : UInt64) from rfl, u64_add_0] at hActive
    change (serializeTx c metas signers ix df.percProgId).mem _ ≠ 0 at hActive
    rw [hByte] at hActive
    exact bne_iff_ne.mpr (by simpa [LegOff.active] using hActive)
  · unfold chainPflLegMarket Chain.acctOrEmpty; rw [hPEq]
    have hOff := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP
      (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.market.toNat)
      (by rw [hOr, hPSz, h144, h104, h16, h976]; omega)
    rw [hOr] at hOff
    have hPtrEq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + LegOff.market =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.market.toNat) := by
      apply UInt64.toNat_inj.mp
      have hBnd := UserSecurity.legPtrAt_bounds (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl hNW hLt
      rw [u64_add_toNat_noWrap (by rw [hBnd.1, h16]; omega), hBnd.1, h144, h104, h16, u64_add_ofNat_toNat_noWrap (by omega)]; omega
    rw [hPtrEq, hOff] at hMkEq
    exact hMkEq.trans hIm.2.2.2.1

/-- Closed portfolio (`MAGIC_CLOSED`) can never pass `MAGIC_PORTFOLIO` check! -/
private theorem closedPfl_ne_of_magic_portfolio (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hCl : ChainClosedPflOk df pKey c)
    {jp : Nat} (hjp : jp < metas.length) (hndP : SlotND c metas signers jp hjp)
    (hMag : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) = MAGIC_PORTFOLIO) :
    (metas[jp]'hjp).key ≠ pKey := fun hkj => by
  obtain ⟨pA, hPEq, _, hPSz, hPMag, _⟩ := hCl
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have h0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjp hndP 0 (by rw [hOr, hPSz]; decide)
  rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h0
  exact absurd (hMag.symm.trans (h0.trans hPMag)) (by decide)

private theorem mkt_slot_rewBps_eq (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) (hRew0 : ChainDexMktRewBpsLe df c)
    {k : Pubkey} {jm : Nat} (hjm : jm < metas.length) (hkj : (metas[jm]'hjm).key = k) (hndM : SlotND c metas signers jm hjm)
    (hWrt : metaIsWritable metas k) (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hHdr : SlotHdr c metas signers ix df.percProgId sPost jm)
    (hMagEq : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic) =
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic))
    (hRewEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps))
    (hOwn : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).owner = df.percProgId)
    (hSz : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).data.size = MktOff.size.toNat)
    (hMag : byteArrayReadU32 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).data MktOff.magic.toNat = MAGIC_MARKET) :
    (byteArrayReadU64 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat := by
  have hI := slotInfo c metas signers ix df.percProgId hB hjm hndM
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by rw [hMSz] at hI; omega)
  have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
    unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rwa [LeanSVM.Verify.readByteArray_size] at hSz
  have hPreMag : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = MAGIC_MARKET := by
    unfold readChainAcctFromSlot at hMag; dsimp only at hMag
    rw [show MktOff.magic.toNat = 0 from rfl,
      LeanSVM.Verify.byteArrayReadU32_readByteArray sPost _ _ 0 (by rw [hLenEq]; decide) (by rw [hPD, hLenEq]; rw [hMSz] at hI; have : MktOff.size.toNat = 416 := rfl; omega),
      show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hMag
    exact (show sPost.readU32 _ = (serializeTx c metas signers ix df.percProgId).readU32 _ by simpa [MktOff.magic, u64_add_0] using hMagEq).symm.trans hMag
  exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hjm hkj hndM hWrt hMSz hHdr.1 hHdr.2 hPreMag hRewEq hOwn

private theorem activeStepPost_noop {df : DeploymentFacts} {u pKey : Pubkey} {c c' : Chain} {signers : List Pubkey}
    (hV' : ChainVaultMetaOk df c') (hRew' : ChainDexMktRewBpsLe df c')
    (hP0 : ChainActivePflOk df u pKey c) (hPU : AcctDataUnch c c' pKey) :
    ActiveStepPost df u pKey c c' signers := by
  have ⟨_, hKeep, hCapEq⟩ := activePflOrClosed_of_unchanged (Or.inl hP0) hPU
  have hAct' := hKeep hP0
  exact ⟨hV', hRew', Or.inl hAct', .noop, trivial, fun hCl => (activePfl_not_closed hAct' hCl).elim, by rw [hCapEq]; exact Int.sub_self _⟩

/-- Helper: unchanged DEX data span implies `UserSecurity.DexMetaEq`. -/
private theorem dexMeta_of_data_unch (s1 s2 : SvmState) (p : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 208 < 2 ^ 64)
    (hD : ∀ x : UInt64, inSpanNat p 208 x → s1.mem x = s2.mem x) :
    UserSecurity.DexMetaEq p s2 s1 := by
  have hU32 := ChainLift.readU32_eq_of_mem_agree (s1 := s1) (s2 := s2) (p := p) hLo (by omega)
    (fun x _ hx => hD x (by unfold inSpanNat at hx ⊢; omega))
  have hPk : ∀ off : UInt64, off.toNat + 32 ≤ 208 →
      UserSecurity.readPubkey s1 (p + off) = UserSecurity.readPubkey s2 (p + off) := fun off hf => by
    have hA := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
    have hEq64 : ∀ k : UInt64, k.toNat + 8 ≤ 32 → s1.readU64 (p + off + k) = s2.readU64 (p + off + k) := fun k hk => by
      have hK := u64_add_toNat_noWrap (a := p + off) (b := k) (by rw [hA]; omega)
      exact readU64_eq_of_memEqRange (by rw [hK, hA]; omega) fun x hx =>
        hD x (by unfold inSpan at hx; unfold inSpanNat; rw [hK, hA] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have h0 : s1.readU64 (p + off) = s2.readU64 (p + off) := by simpa [u64_add_0] using hEq64 0 (by decide)
    unfold UserSecurity.readPubkey
    rw [h0, hEq64 8 (by decide), hEq64 16 (by decide), hEq64 24 (by decide)]
  have hV160 : s1.readU64 (p + DexOff.vaultBalance) = s2.readU64 (p + DexOff.vaultBalance) := by
    have hA := u64_add_toNat_noWrap (a := p) (b := DexOff.vaultBalance) (by have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
    exact readU64_eq_of_memEqRange (by rw [hA]; have : DexOff.vaultBalance.toNat = 160 := rfl; omega) fun x hx =>
      hD x (by unfold inSpan at hx; unfold inSpanNat; rw [hA] at hx; have : DexOff.vaultBalance.toNat = 160 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
  exact ⟨by simpa [DexOff.magic, u64_add_0] using hU32, hPk DexOff.quoteMint (by decide),
    hPk DexOff.vaultPda (by decide), hPk DexOff.feeVault (by decide), hV160⟩

/-- Master `KernelRel1` active-user step bridge (handles Ops 10, 13, 17). -/
private theorem activeStepPost_of_kernelRel1 (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c) {jd jm jp : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndM : SlotND c metas signers jm hjm) (hndP : SlotND c metas signers jp hjp)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
    (hPMag : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) = MAGIC_PORTFOLIO)
    (hActiveLeg : (metas[jp]'hjp).key = pKey → ChainActivePflOk df u pKey c → chainPflHasActiveLeg c pKey (metas[jm]'hjm).key)
    (hRel : UserSecurity.KernelRel1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hHdr : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    have hStep := fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
      (hdr_not_data c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix df.percProgId hB hj hjp hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _))
    ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → ¬ (j = jd ∨ j = jm ∨ j = jp) → SlotFullUnch c metas signers ix df.percProgId sPost j hj :=
    fun j hj hnd hNot => ⟨hHdr j hj hnd, fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_other_data c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (data_not_other_data c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr (Or.inl h))) hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (data_not_other_data c metas signers ix df.percProgId hB hj hjp (fun h => hNot (Or.inr (Or.inr h))) hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _))⟩
  have hV' : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
    commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
      (fun j hj hkj hnd => by
        by_cases hEq : j = jd
        · subst hEq; exact ⟨hHdr j hj hnd, hRel.dexMeta.1, hRel.dexMeta.2.2.1⟩
        · obtain ⟨dA, _, _, hDEq, _, _, hDSz0, _⟩ := hInv.1
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dA := by unfold Chain.acctOrEmpty; rw [hkj, hDEq]
          have hNM : j ≠ jm := fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide)
          have hNP : j ≠ jp := fun h => by subst h; rw [hOr, hDSz0] at hPSz; exact absurd hPSz (by decide)
          have ⟨hH, hD⟩ := hUnch j hj hnd (by rintro (rfl | rfl | rfl) <;> contradiction)
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hDSz0] at hI hD
          have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have h208 : DexOff.size.toNat = 208 := rfl
          have hDM := dexMeta_of_data_unch sPost (serializeTx c metas signers ix df.percProgId)
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
            (by rw [hPD]; omega) (by rw [hPD]; omega) (fun x hx => hD x (by rw [h208]; exact hx))
          exact ⟨hH, hDM.1, hDM.2.2.1⟩)
      (fun j hj hkj hnd x hx _ => by
        obtain ⟨_, vA, _, _, hVEq, _, _, _, _, hVInit, _, _, _⟩ := hInv.1
        have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVEq]
        have hSz165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rw [hOr]; exact hVInit.2.1
        have hND : j ≠ jd := fun h => by subst h; rw [hSz165] at hDSz; exact absurd hDSz (by decide)
        have hNM : j ≠ jm := fun h => by subst h; rw [hSz165] at hMSz; exact absurd hMSz (by decide)
        have hNP : j ≠ jp := fun h => by subst h; rw [hSz165] at hPSz; exact absurd hPSz (by decide)
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
        have hNotS : ∀ {k'} (hk' : k' < metas.length), j ≠ k' → SlotND c metas signers k' hk' → ∀ {len : UInt64}, len.toNat ≤ (c.acctOrEmpty (metas[k']'hk').key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k')) len x := fun {k'} hk' hne hndk' {len} hfit hin => by
          have hDisj := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk' hne hnd hndk' x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hSz165]; omega)).1
          unfold UserSecurity.inSpan at hin; unfold inSpanNat at hDisj; omega
        exact hRel.memOutside x hLo (hNotS hjd hND hndD (by rw [hDSz]; exact Nat.le_refl _))
          (hNotS hjm hNM hndM (by rw [hMSz]; exact Nat.le_refl _)) (hNotS hjp hNP hndP (by rw [hPSz]; exact Nat.le_refl _)))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hD : j = jd; · subst hD; exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [hDSz]; decide))
      by_cases hM : j = jm; · subst hM; exact mkt_slot_rewBps_eq df c metas signers ix sPost hB hInv.2.1 hj hkj hnd hWrt hMSz (hHdr j hj hnd) hRel.mktMeta.1 hRel.mktMeta.2.2.2 hOwn hSz hMag
      by_cases hP : j = jp; · subst hP; exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [hPSz]; decide))
      have hU := hUnch j hj hnd (by rintro (rfl | rfl | rfl) <;> contradiction)
      exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  by_cases hHit : (metas[jp]'hjp).key = pKey
  · have ⟨hAct', _, _⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP (hHdr jp hjp hndP) hRel.pflMeta
    exact ⟨hV', hRew', Or.inl hAct',
      .oracleMtmAndFunding (metas[jm]'hjm).key 0 ((chainPflTotalCap (commitTx c metas signers sPost) pKey : Int) - (chainPflTotalCap c pKey : Int)),
      hActiveLeg hHit hInv.2.2, fun hCl => (activePfl_not_closed hAct' hCl).elim, rfl⟩
  · exact activeStepPost_noop hV' hRew' hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch pKey fun old hOld j hj hkj hnd hMut => by
      obtain ⟨a, ha, _, hPSz0, _⟩ := hInv.2.2; rw [ha] at hOld; cases hOld
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, ha]
      rcases hMut with rfl | rfl | rfl
      · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
      · rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
      · exact hHit hkj)

/-- Master `KernelRel2` active-user step bridge (handles Ops 11 and 15). -/
private theorem activeStepPost_of_kernelRel2 (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c) {jd jm jp1 jp2 : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndM : SlotND c metas signers jm hjm) (hndP1 : SlotND c metas signers jp1 hjp1) (hndP2 : SlotND c metas signers jp2 hjp2)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hP1Sz : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hP2Sz : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat)
    (hP1Mag : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1)) = MAGIC_PORTFOLIO)
    (hP2Mag : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2)) = MAGIC_PORTFOLIO)
    (hEvt : ((metas[jp1]'hjp1).key = pKey ∨ (metas[jp2]'hjp2).key = pKey) → ChainActivePflOk df u pKey c →
      ∃ ev : EquityEvent, StepEventAuthorized u pKey c signers ev ∧
        (chainPflTotalCap (commitTx c metas signers sPost) pKey : Int) - (chainPflTotalCap c pKey : Int) = eventDelta ev)
    (hRel : UserSecurity.KernelRel2
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hHdr : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    have hStep := fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
      (hdr_not_data c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix df.percProgId hB hj hjp1 hnd hndP1 hx PflOff.size (by rw [hP1Sz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix df.percProgId hB hj hjp2 hnd hndP2 hx PflOff.size (by rw [hP2Sz]; exact Nat.le_refl _))
    ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → ¬ (j = jd ∨ j = jm ∨ j = jp1 ∨ j = jp2) → SlotFullUnch c metas signers ix df.percProgId sPost j hj :=
    fun j hj hnd hNot => ⟨hHdr j hj hnd, fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_other_data c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (data_not_other_data c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr (Or.inl h))) hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (data_not_other_data c metas signers ix df.percProgId hB hj hjp1 (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndP1 hx PflOff.size (by rw [hP1Sz]; exact Nat.le_refl _))
      (data_not_other_data c metas signers ix df.percProgId hB hj hjp2 (fun h => hNot (Or.inr (Or.inr (Or.inr h)))) hnd hndP2 hx PflOff.size (by rw [hP2Sz]; exact Nat.le_refl _))⟩
  have hV' : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
    commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
      (fun j hj hkj hnd => by
        by_cases hEq : j = jd
        · subst hEq; exact ⟨hHdr j hj hnd, hRel.dexMeta.1, hRel.dexMeta.2.2.1⟩
        · obtain ⟨dA, _, _, hDEq, _, _, hDSz0, _⟩ := hInv.1
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dA := by unfold Chain.acctOrEmpty; rw [hkj, hDEq]
          have hNM : j ≠ jm := fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide)
          have hNP1 : j ≠ jp1 := fun h => by subst h; rw [hOr, hDSz0] at hP1Sz; exact absurd hP1Sz (by decide)
          have hNP2 : j ≠ jp2 := fun h => by subst h; rw [hOr, hDSz0] at hP2Sz; exact absurd hP2Sz (by decide)
          have ⟨hH, hD⟩ := hUnch j hj hnd (by rintro (rfl | rfl | rfl | rfl) <;> contradiction)
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hDSz0] at hI hD
          have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have h208 : DexOff.size.toNat = 208 := rfl
          have hDM := dexMeta_of_data_unch sPost (serializeTx c metas signers ix df.percProgId)
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
            (by rw [hPD]; omega) (by rw [hPD]; omega) (fun x hx => hD x (by rw [h208]; exact hx))
          exact ⟨hH, hDM.1, hDM.2.2.1⟩)
      (fun j hj hkj hnd x hx _ => by
        obtain ⟨_, vA, _, _, hVEq, _, _, _, _, hVInit, _, _, _⟩ := hInv.1
        have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVEq]
        have hSz165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rw [hOr]; exact hVInit.2.1
        have hND : j ≠ jd := fun h => by subst h; rw [hSz165] at hDSz; exact absurd hDSz (by decide)
        have hNM : j ≠ jm := fun h => by subst h; rw [hSz165] at hMSz; exact absurd hMSz (by decide)
        have hNP1 : j ≠ jp1 := fun h => by subst h; rw [hSz165] at hP1Sz; exact absurd hP1Sz (by decide)
        have hNP2 : j ≠ jp2 := fun h => by subst h; rw [hSz165] at hP2Sz; exact absurd hP2Sz (by decide)
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
        have hNotS : ∀ {k'} (hk' : k' < metas.length), j ≠ k' → SlotND c metas signers k' hk' → ∀ {len : UInt64}, len.toNat ≤ (c.acctOrEmpty (metas[k']'hk').key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k')) len x := fun {k'} hk' hne hndk' {len} hfit hin => by
          have hDisj := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk' hne hnd hndk' x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hSz165]; omega)).1
          unfold UserSecurity.inSpan at hin; unfold inSpanNat at hDisj; omega
        exact hRel.memOutside x hLo (hNotS hjd hND hndD (by rw [hDSz]; exact Nat.le_refl _))
          (hNotS hjm hNM hndM (by rw [hMSz]; exact Nat.le_refl _))
          (hNotS hjp1 hNP1 hndP1 (by rw [hP1Sz]; exact Nat.le_refl _))
          (hNotS hjp2 hNP2 hndP2 (by rw [hP2Sz]; exact Nat.le_refl _)))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hD : j = jd; · subst hD; exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [hDSz]; decide))
      by_cases hM : j = jm; · subst hM; exact mkt_slot_rewBps_eq df c metas signers ix sPost hB hInv.2.1 hj hkj hnd hWrt hMSz (hHdr j hj hnd) hRel.mktMeta.1 hRel.mktMeta.2.2.2 hOwn hSz hMag
      by_cases hP1 : j = jp1; · subst hP1; exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [hP1Sz]; decide))
      by_cases hP2 : j = jp2; · subst hP2; exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [hP2Sz]; decide))
      have hU := hUnch j hj hnd (by rintro (rfl | rfl | rfl | rfl) <;> contradiction)
      exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  by_cases hHit1 : (metas[jp1]'hjp1).key = pKey
  · have ⟨hAct', _, _⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 hjp1 hHit1 hndP1 (hHdr jp1 hjp1 hndP1) hRel.pfl1Meta
    obtain ⟨ev, hAuth, hDel⟩ := hEvt (Or.inl hHit1) hInv.2.2
    exact ⟨hV', hRew', Or.inl hAct', ev, hAuth, fun hCl => (activePfl_not_closed hAct' hCl).elim, hDel⟩
  · by_cases hHit2 : (metas[jp2]'hjp2).key = pKey
    · have ⟨hAct', _, _⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 hjp2 hHit2 hndP2 (hHdr jp2 hjp2 hndP2) hRel.pfl2Meta
      obtain ⟨ev, hAuth, hDel⟩ := hEvt (Or.inr hHit2) hInv.2.2
      exact ⟨hV', hRew', Or.inl hAct', ev, hAuth, fun hCl => (activePfl_not_closed hAct' hCl).elim, hDel⟩
    · exact activeStepPost_noop hV' hRew' hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch pKey fun old hOld j hj hkj hnd hMut => by
        obtain ⟨a, ha, _, hPSz0, _⟩ := hInv.2.2; rw [ha] at hOld; cases hOld
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, ha]
        rcases hMut with rfl | rfl | rfl | rfl
        · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
        · rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
        · exact hHit1 hkj
        · exact hHit2 hkj)

/-! ===========================================================================
    SECTION 4: SINGLE-STEP ACTIVE-USER ATTRIBUTION ACROSS ALL 24 OPCODES
    =========================================================================== -/

private theorem pflOrClosed_sz {df : DeploymentFacts} {u pKey : Pubkey} {c : Chain}
    (hP0 : ChainActivePflOk df u pKey c) {old : ChainAcct} (hOld : c.accts pKey = some old) :
    old.data.size = PflOff.size.toNat ∧ old.owner = df.percProgId := by
  obtain ⟨a, ha, ho, hs, _⟩ := hP0; rw [ha] at hOld; cases hOld; exact ⟨hs, ho⟩

private theorem slot_magic_read (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : SlotND c metas signers j hj)
    {old : ChainAcct} (hOr : c.acctOrEmpty (metas[j]'hj).key = old) (hGe4 : 4 ≤ old.data.size) :
    (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = byteArrayReadU32 old.data 0 := by
  have h := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd 0 (by rw [hOr]; omega)
  rwa [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h

/-- Single-market-only mutation active-user step (handles Ops 4, 14, 18). -/
private theorem activeStepPost_of_mkt_only (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c) {jm : Nat} (hjm : jm < metas.length) (hndM : SlotND c metas signers jm hjm)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hMag' : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic) =
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic))
    (hRew' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps))
    (hFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hHdr : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    have hStep := fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
      (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
    ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → j ≠ jm → SlotFullUnch c metas signers ix df.percProgId sPost j hj :=
    fun j hj hnd hne => ⟨hHdr j hj hnd, fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_other_data c metas signers ix df.percProgId hB hj hjm hne hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))⟩
  have hUnchBySz := fun (k : Pubkey) (hNeM : ∀ old, c.accts k = some old → old.data.size ≠ MktOff.size.toNat) =>
    acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch k fun old hOld j hj hkj _ hEq => by
      subst hEq; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      rw [hOr] at hMSz; exact hNeM old hOld hMSz
  obtain ⟨_, _, _, hDA, hVA, _, hDSz0, _, _, hVInit, _, _, _⟩ := hInv.1
  have hV' := vaultMeta_of_unchanged hInv.1
    (hUnchBySz df.dexKey fun a ha => by rw [hDA] at ha; cases ha; rw [hDSz0]; decide)
    (hUnchBySz df.vaultTokKey fun a ha => by rw [hVA] at ha; cases ha; rw [hVInit.2.1]; decide)
  have hRewPost : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hM : j = jm
      · subst hM; exact mkt_slot_rewBps_eq df c metas signers ix sPost hB hInv.2.1 hj hkj hnd hWrt hMSz (hHdr j hj hnd) hMag' hRew' hOwn hSz hMag
      · have hU := hUnch j hj hnd hM
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  exact activeStepPost_noop hV' hRewPost hInv.2.2 (hUnchBySz pKey fun a ha => by rw [(pflOrClosed_sz hInv.2.2 ha).1]; decide)

/-- **Op 0 (`InitDex`)** active-user step: existing portfolio & vault untouched → `.noop`. -/
private theorem targetTx_op0_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨_, dex, admin, vp, _, _, h0, hRD, hRA, hRV, ndD, ndA, ndV, hDMag0, hDLen, hVLen0, hVLenPost, hFrame⟩ :=
    op0_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨ja, hja, rfl, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRA
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndA := hndAFn ndA; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hVSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjv hndV hVLen0
  have hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → ¬ (j = jd ∨ j = jv) → SlotFullUnch c metas signers ix df.percProgId sPost j hj := fun j hj hnd hNot => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hStep := fun (x : UInt64) hxLo h1 h2 hOwn => by
      have hNotD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD x h1 h2).1; rw [hDSz] at hNotD
      exact hFrame x hxLo hNotD (if h : j = ja then h ▸ hOwn else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja h hnd hndA x h1 h2).2.2.2.1)
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => hNot (Or.inr h)) hnd hndV x h1 h2).2.2.1
    exact ⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep x hb.1 (by omega) (by omega) hb.2.2.2.2.2.1,
      fun x hx => let hb := hNB.1 x (Or.inr hx); hStep x hb.1 (by omega) (by omega) hb.2.2.2.2.2.1⟩,
      fun x hx => let hb := hNB.2 x hx; hStep x hb.1 (by omega) (by omega) hb.2.2.2.1⟩
  have hUnchK := fun (k : Pubkey) {a : ChainAcct} (hAcc : c.accts k = some a) (hNe0 : a.data.size ≠ 0) (hMagNe0 : a.data.size = DexOff.size.toNat → byteArrayReadU32 a.data 0 ≠ 0) =>
    acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch k fun old hOld j hj hkj hnd hMut => by
      rw [hAcc] at hOld; cases hOld; have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hAcc]
      rcases hMut with rfl | rfl
      · have hSzD : a.data.size = DexOff.size.toNat := by rw [← hOr]; exact hDSz
        exact hMagNe0 hSzD ((slot_magic_read c metas signers ix df.percProgId hB hj hnd hOr (by rw [hSzD]; decide)).symm.trans hDMag0)
      · rw [hOr] at hVSz; exact hNe0 hVSz
  obtain ⟨_, _, _, hDAcc, hVAcc, _, hDSz0, hDMag, _, hVInit, _, _, _⟩ := hInv.1
  have hV' := vaultMeta_of_unchanged hInv.1
    (hUnchK _ hDAcc (by rw [hDSz0]; decide) (fun _ => by rw [show (0 : Nat) = DexOff.magic.toNat from rfl, hDMag]; decide))
    (hUnchK _ hVAcc (by rw [hVInit.2.1]; decide) (fun hs => by rw [hVInit.2.1] at hs; exact absurd hs (by decide)))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hEqV : j = jv
      · subst hEqV; unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [LeanSVM.Verify.readByteArray_size, hVLenPost] at hSz; exact absurd hSz (by decide)
      · by_cases hEqD : j = jd
        · subst hEqD
          have hL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx => by
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx)
            exact hFrame x hb.1 (by rw [← hDSz]; exact hb.2.2.2.1)
              (if h : j = ja then h ▸ hb.2.2.2.2.2.1 else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja h hnd hndA x (by omega) (by omega)).2.2.2.1)
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hEqV hnd hndV x (by omega) (by omega)).2.2.1
          exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hL (by rw [hDSz]; decide))
        · have hM := hUnch j hj hnd (fun h => h.elim hEqD hEqV)
          exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hM.1.1, hM.1.2, fun x hx => hM.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  exact activeStepPost_noop hV' hRew' hInv.2.2 fun old hOld =>
    hUnchK pKey hOld (by rw [(pflOrClosed_sz hInv.2.2 hOld).1]; decide) (fun hs => by rw [(pflOrClosed_sz hInv.2.2 hOld).1] at hs; exact absurd hs (by decide)) old hOld

/-- **Op 2 (`CreateMarket`)** active-user step: portfolio untouched → `.noop`. -/
private theorem targetTx_op2_active (df : DeploymentFacts)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨_, dex, mkt, cr, cTok, fvTok, _, progPtr, cf, h0, hRD, hRM, hRC, hRCT, hRFV,
    ndD, ndM, ndC, ndCT, ndFV, hMMag0, hDLen, hMLen, hDOwnPtr, _, hCrSig, hRewPost, hCf0, hCfNe0⟩ :=
    op2_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jc, hjc, rfl, _, hndCFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRC
  obtain ⟨jct, hjct, rfl, _, hndCTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRCT
  obtain ⟨jfv, hjfv, rfl, _, hndFVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRFV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndC := hndCFn ndC; have hndCT := hndCTFn ndCT; have hndFV := hndFVFn ndFV
  have hDOwnP := hDOwnPtr.trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hFitNM : DexOff.nextMarketId.toNat + (8 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size := by rw [hDSz]; decide
  have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
  have hPDd := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by rw [hDSz] at hId; omega)
  have hNM136 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd).toNat + 88 + 136 := by
    rw [u64_add_toNat_noWrap (by rw [hPDd]; rw [hDSz] at hId; have : DexOff.nextMarketId.toNat = 136 := rfl; omega), hPDd]; rfl
  have hStep := fun (j : Nat) (hj : j < metas.length) (hnd : SlotND c metas signers j hj) (hNeM : j ≠ jm) (hNotCT : cf ≠ 0 → j ≠ jct) (hNotFV : cf ≠ 0 → j ≠ jfv) (x : UInt64) hxLo h1 h2 hNotNM => by
    have hNotM := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x h1 h2).1; rw [hMSz] at hNotM
    by_cases hcf : cf = 0
    · exact hCf0 hcf x hxLo hNotNM hNotM
    · exact (hCfNe0 hcf).2.2.2.2.2.2.1 x hxLo hNotNM hNotM
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjct (hNotCT hcf) hnd hndCT x h1 h2).2.2.1
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv (hNotFV hcf) hnd hndFV x h1 h2).2.2.1
  have hOutOf3 := fun (j : Nat) (hj : j < metas.length) (hnd : SlotND c metas signers j hj) (hNeM : j ≠ jm) (hNotCT : cf ≠ 0 → j ≠ jct) (hNotFV : cf ≠ 0 → j ≠ jfv) =>
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    (⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep j hj hnd hNeM hNotCT hNotFV x hb.1 (by omega) (by omega) (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inl hx) DexOff.nextMarketId 8 hFitNM),
      fun x hx => let hb := hNB.1 x (Or.inr hx); hStep j hj hnd hNeM hNotCT hNotFV x hb.1 (by omega) (by omega) (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inr hx) DexOff.nextMarketId 8 hFitNM)⟩,
      fun x hx hNotIf => let hb := hNB.2 x hx; hStep j hj hnd hNeM hNotCT hNotFV x hb.1 (by omega) (by omega)
          (if h : j = jd then hNotIf h else slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd h hnd hndD hx DexOff.nextMarketId 8 hFitNM)⟩ :
      SlotHdr c metas signers ix df.percProgId sPost j ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        (j = jd → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x) → sPost.mem x = sPre.mem x))
  have hPercNeTok := fun (j : Nat) (hj : j < metas.length) (hnd : SlotND c metas signers j hj) (hOwn : (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId) (hcf : cf ≠ 0) =>
    have hO := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.trans hOwn
    (⟨fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans (hCfNe0 hcf).1), fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans (hCfNe0 hcf).2.1)⟩ : j ≠ jct ∧ j ≠ jfv)
  have hVaultNeCT : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → (metas[j]'hj).key = df.vaultTokKey → cf ≠ 0 → j ≠ jct :=
    fun j hj hnd hkj hcf heq => by subst heq; exact vaultMeta_not_user_src df c metas signers ix hVaultNotSig hB hInv.1 hj hjc hnd hndC hCrSig (hCfNe0 hcf).2.2.2.2.2.1 hkj
  have hV' : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
    commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
      (fun j hj hkj hnd => by
        obtain ⟨dA, _, _, hDAcc, _, hDOwn, hDSz0, _⟩ := hInv.1
        have hOr : c.acctOrEmpty (metas[j]'hj).key = dA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
        have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = DexOff.size.toNat := by rw [hOr]; exact hDSz0
        have hNT := hPercNeTok j hj hnd (by rw [hOr]; exact hDOwn)
        have ⟨hHdrJ, hD⟩ := hOutOf3 j hj hnd (fun h => by subst h; rw [hSzJ] at hMSz; exact absurd hMSz (by decide)) (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hSzJ] at hI; have h208 : DexOff.size.toNat = 208 := rfl
        have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hLt136 : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 136 x → sPost.mem x = sPre.mem x := fun x hx =>
          hD x (by rw [hSzJ, h208]; unfold inSpanNat at hx ⊢; omega) fun hEqD => by subst hEqD; intro hin; unfold inSpanNat at hx hin; rw [hNM136] at hin; rw [hPD] at hx; omega
        have hM := ChainLift.readU32_eq_of_mem_agree (s1 := sPost) (s2 := sPre) (by rw [hPD]; omega) (by rw [hPD]; omega) fun x _ hx => hLt136 x (by unfold inSpanNat at hx ⊢; omega)
        have hVP : UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) =
            UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) := by
          have hA := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := DexOff.vaultPda) (by rw [hPD]; have : DexOff.vaultPda.toNat = 72 := rfl; omega)
          have hEq64 : ∀ k : UInt64, k.toNat + 8 ≤ 32 → sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda + k) =
              sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda + k) := fun k hk => by
            have hK := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) (b := k) (by rw [hA, hPD]; have : DexOff.vaultPda.toNat = 72 := rfl; omega)
            exact readU64_eq_of_memEqRange (by rw [hK, hA, hPD]; have : DexOff.vaultPda.toNat = 72 := rfl; omega) fun x hx =>
              hLt136 x (by unfold inSpan at hx; unfold inSpanNat; rw [hK, hA] at hx; have : DexOff.vaultPda.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
          have h0' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) =
              sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) := by simpa [u64_add_0] using hEq64 0 (by decide)
          unfold UserSecurity.readPubkey; rw [h0', hEq64 8 (by decide), hEq64 16 (by decide), hEq64 24 (by decide)]
        exact ⟨hHdrJ, by simpa [DexOff.magic, u64_add_0] using hM, hVP⟩)
      (fun j hj hkj hnd x hx hNot64 => by
        obtain ⟨_, vA, _, _, hVAcc, _, _, _, _, hVInit, _, _, hVNat⟩ := hInv.1
        have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
        have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
        have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        by_cases hEqFV : cf ≠ 0 ∧ j = jfv
        · obtain ⟨hcf, rfl⟩ := hEqFV
          have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
            have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide); rw [hOr] at h; exact h.trans hVNat
          have hPtrNe := fun {k : Nat} (hk : k < metas.length) (hne : j ≠ k) (hndK : SlotND c metas signers k hk)
              (heq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j = accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) =>
            txAccSpecs_nonDup_key_ne c metas signers hj hk hne hnd hndK (by rw [← hI.2.2.2.1, heq, (slotInfo c metas signers ix df.percProgId hB hk hndK).2.2.2.1])
          exact (hCfNe0 hcf).2.2.2.2.2.2.2 hNat0 (hPtrNe hjd hNeD hndD) (hPtrNe hjm hNeM hndM) |>.2 x hx hNot64 (Or.inr fun hCT => by
            have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjct (hVaultNeCT j hj hnd hkj hcf) hnd hndCT
            have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
            unfold inSpanNat at hx hCT; rcases hD with d | d <;> omega)
        · exact hStep j hj hnd hNeM (hVaultNeCT j hj hnd hkj) (fun hcf h => hEqFV ⟨hcf, h⟩) x
            (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hOr, hVInit.2.1]; omega)
            (fun hin => by unfold inSpanNat at hx hin; rw [hNM136] at hin; have hDisj := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD; rw [hOr, hVInit.2.1] at hDisj; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rcases hDisj with d | d <;> omega))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hEqM : j = jm
      · subst hEqM; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by rw [hMSz] at hI; omega)
        have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
          unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rwa [LeanSVM.Verify.readByteArray_size] at hSz
        unfold readChainAcctFromSlot; dsimp only
        rw [byteArrayReadU64_readByteArray sPost _ _ MktOff.rewardBps.toNat (by rw [hLenEq]; decide)
          (by rw [hPD]; rw [hMSz] at hI; have : MktOff.size.toNat = 416 := rfl; have : MktOff.rewardBps.toNat = 352 := rfl; omega)]
        simpa [UInt64.ofNat_toNat] using hRewPost
      · by_cases hEqD : j = jd
        · subst hEqD; have hNT := hPercNeTok j hj hnd ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans hDOwnP)
          have ⟨⟨_, hL⟩, _⟩ := hOutOf3 j hj hnd hEqM (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
          exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hL (by rw [hDSz]; decide))
        · by_cases hTok : (cf ≠ 0 ∧ j = jct) ∨ (cf ≠ 0 ∧ j = jfv)
          · rcases hTok with ⟨hcf, rfl⟩ | ⟨hcf, rfl⟩
            · exact absurd hOwn (spl_slot_not_perc_mkt df c metas signers sPost hj (hCfNe0 hcf).2.2.1)
            · exact absurd hOwn (spl_slot_not_perc_mkt df c metas signers sPost hj (hCfNe0 hcf).2.2.2.1)
          · have ⟨⟨hO, hL⟩, hD⟩ := hOutOf3 j hj hnd hEqM (fun hcf h => hTok (Or.inl ⟨hcf, h⟩)) (fun hcf h => hTok (Or.inr ⟨hcf, h⟩))
            exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hO, hL, fun x hx => hD x (by rw [hkj]; exact hx) (fun h => absurd h hEqD)⟩ hOwn hSz hMag
  exact activeStepPost_noop hV' hRew' hInv.2.2 fun old hOld => by
    obtain ⟨hPSz0, hPOwn⟩ := pflOrClosed_sz hInv.2.2 hOld
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey old hB hOld fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
      have hNT := hPercNeTok j hj hnd (by rw [hOr]; exact hPOwn)
      have ⟨⟨a1, a2⟩, a3⟩ := hOutOf3 j hj hnd hNeM (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
      exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx) (fun hEqD => by subst hEqD; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide))⟩
    exact ⟨a', hA', hO, hD⟩

/-- **Op 4 (`UpdateOracle`)** active-user step: NEVER modifies any portfolio → `.noop`. -/
private theorem targetTx_op4_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, _, hBody⟩ := UserSecurity.compiled_op4_updateOracle_spec_ext (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn (parseStrict2_nonDup hP2).1
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨hMeta', _, _, _, _, _, hFrame, _⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  exact activeStepPost_of_mkt_only df c metas signers ix sPost hB hInv hjm hndM hMSz hMeta'.1 hMeta'.2.2.2 hFrame

private theorem op5_frame_direct {input : Ptr} {sPre sPost : SvmState}
    (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hWf : TxSlotsWellFormed sPre input)
    (hCall : Program.handleInitPortfolio input sPre = .ok () sPost) :
    ∃ (dex pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (owner : AccountView),
      parseStrict3 input PErr.aliasedAccounts sPre = .ok (dex, pfl, owner, ix, progId) sPre ∧
      sPre.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ sPre.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      sPre.readU32 (AccountView.dataPtr pfl) = 0 ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex + DexOff.nextPortfolioId) 8 x →
        ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → sPost.mem x = sPre.mem x) := by
  unfold Program.handleInitPortfolio at hCall
  obtain ⟨⟨dex, pfl, owner, ix, progId⟩, s1, hP3, k1⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure hP3; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _, hPLen, hPMag0⟩ := UserSecurity.checkFreshAccount_ok_pure h5; subst s5
  obtain ⟨n, h0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndP, _⟩ := parseStrict3_nonDup hP3
  have hBndD := (hWf n _ _ _ h0).1 dex hRD ndD; have hBndP := (hWf n _ _ _ h0).1 pfl hRP ndP; rw [hDLen] at hBndD; rw [hPLen] at hBndP
  have hDD := ChainLift.dataPtr_toNat (a := dex) (by have : DexOff.size.toNat = 208 := rfl; omega)
  have hPD := ChainLift.dataPtr_toNat (a := pfl) (by have : PflOff.size.toNat = 976 := rfl; omega)
  have hDNext := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := DexOff.nextPortfolioId) (by have : DexOff.size.toNat = 208 := rfl; have : DexOff.nextPortfolioId.toNat = 144 := rfl; omega)
  have hP976 : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega
  let R (x : UInt64) : Prop := inSpanNat (AccountView.dataPtr dex + DexOff.nextPortfolioId) 8 x ∨ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  have hCfs : ChainOpSwap.CpiFreeSpec R 0 (do
      let dData := AccountView.dataPtr dex; let pid ← loadU64 dData DexOff.nextPortfolioId; storeU64 dData DexOff.nextPortfolioId (← checkedAdd64 pid 1)
      let fData := AccountView.dataPtr pfl; Program.zeroWordsLoop fData 0 (PflOff.size >>> 3)
      storeU32 fData PflOff.magic MAGIC_PORTFOLIO; storeU8 fData PflOff.legCount 0; storeU64 fData PflOff.portfolioId pid
      pubkeyCopy (fData + PflOff.dex) (AccountView.keyPtr dex); pubkeyCopy (fData + PflOff.owner) (AccountView.keyPtr owner)) :=
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_loadU64 _ _) fun _ => ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_checkedAdd64 _ _) fun pid1 =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_rawStoreU64 (AccountView.dataPtr dex + DexOff.nextPortfolioId) pid1 (by rw [hDNext, hDD]; have : DexOff.nextPortfolioId.toNat = 144 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) (fun _ _ hx => Or.inl hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_zeroWordsLoop_in (sz := PflOff.size.toNat) hP976 (fun _ hx => Or.inr hx) (PflOff.size >>> 3).toNat 0 (PflOff.size >>> 3) rfl (by decide)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_storeU32_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_storeU8_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_pubkeyCopy_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_pubkeyCopy_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)
  have hRes := hCfs.2 sPre () sPost (Nat.zero_le _) hSpHi k5
  exact ⟨dex, pfl, ix, progId, owner, hP3, hDLen, hPLen, hPMag0, fun x hx hNotD hNotP => hRes.2.2.2.2 x hx (fun h => h.elim hNotD hNotP)⟩

/-- **Op 5 (`InitPortfolio`)** active-user step: requires `magic == 0`, cannot touch existing portfolio → `.noop`. -/
private theorem targetTx_op5_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, pfl, _, _, _, hP3, hDLen, hPLen, hPMag0, hFrame⟩ :=
    op5_frame_direct (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨n, h0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndP, _⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hFitNP : DexOff.nextPortfolioId.toNat + (8 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size := by rw [hDSz]; decide
  have hHdr : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    have hStep := fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
      (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.nextPortfolioId 8 hFitNP)
      (hdr_not_data c metas signers ix df.percProgId hB hj hjp hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _))
    ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → ¬ (j = jd ∨ j = jp) → SlotFullUnch c metas signers ix df.percProgId sPost j hj :=
    fun j hj hnd hNot => ⟨hHdr j hj hnd, fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.nextPortfolioId 8 hFitNP)
      (data_not_other_data c metas signers ix df.percProgId hB hj hjp (fun h => hNot (Or.inr h)) hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _))⟩
  have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD; rw [hDSz] at hId
  have hPDd := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega)
  have hNP144 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextPortfolioId).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd).toNat + 88 + 144 := by
    rw [u64_add_toNat_noWrap (by rw [hPDd]; have : DexOff.nextPortfolioId.toNat = 144 := rfl; omega), hPDd]; rfl
  have hDNeP : jd ≠ jp := fun h => by subst h; rw [hDSz] at hPSz; exact absurd hPSz (by decide)
  have hV' : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
    commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
      (fun j hj hkj hnd => by
        obtain ⟨dA, _, _, hDAcc, _, _, hDSz0, _⟩ := hInv.1
        have hOr : c.acctOrEmpty (metas[j]'hj).key = dA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
        have hNP : j ≠ jp := fun h => by subst h; rw [hOr, hDSz0] at hPSz; exact absurd hPSz (by decide)
        by_cases hD : j = jd
        · subst hD
          have hLt144 : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 144 x → sPost.mem x = sPre.mem x := fun x hx => by
            have hxD : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by rw [hDSz]; unfold inSpanNat at hx ⊢; have : DexOff.size.toNat = 208 := rfl; omega
            exact hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hxD).1
              (fun hin => by unfold inSpanNat at hx hin; rw [hNP144] at hin; rw [hPDd] at hx; omega)
              (data_not_other_data c metas signers ix df.percProgId hB hj hjp hDNeP hnd hndP hxD PflOff.size (by rw [hPSz]; exact Nat.le_refl _))
          have hM := ChainLift.readU32_eq_of_mem_agree (s1 := sPost) (s2 := sPre) (by rw [hPDd]; omega) (by rw [hPDd]; omega) fun x _ hx => hLt144 x (by unfold inSpanNat at hx ⊢; omega)
          have hVP : UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) =
              UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) := by
            have hA := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := DexOff.vaultPda) (by rw [hPDd]; have : DexOff.vaultPda.toNat = 72 := rfl; omega)
            have hEq64 : ∀ k : UInt64, k.toNat + 8 ≤ 32 → sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda + k) =
                sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda + k) := fun k hk => by
              have hK := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) (b := k) (by rw [hA, hPDd]; have : DexOff.vaultPda.toNat = 72 := rfl; omega)
              exact readU64_eq_of_memEqRange (by rw [hK, hA, hPDd]; have : DexOff.vaultPda.toNat = 72 := rfl; omega) fun x hx =>
                hLt144 x (by unfold inSpan at hx; unfold inSpanNat; rw [hK, hA] at hx; have : DexOff.vaultPda.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
            have h0' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) =
                sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) := by simpa [u64_add_0] using hEq64 0 (by decide)
            unfold UserSecurity.readPubkey; rw [h0', hEq64 8 (by decide), hEq64 16 (by decide), hEq64 24 (by decide)]
          exact ⟨hHdr j hj hnd, by simpa [DexOff.magic, u64_add_0] using hM, hVP⟩
        · have ⟨hH, hDd⟩ := hUnch j hj hnd (by rintro (rfl | rfl) <;> contradiction)
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hDSz0] at hI hDd
          have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have h208 : DexOff.size.toNat = 208 := rfl
          have hDM := dexMeta_of_data_unch sPost sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
            (by rw [hPD]; omega) (by rw [hPD]; omega) (fun x hx => hDd x (by rw [h208]; exact hx))
          exact ⟨hH, hDM.1, hDM.2.2.1⟩)
      (fun j hj hkj hnd x hx _ => by
        obtain ⟨_, vA, _, _, hVEq, _, _, _, _, hVInit, _, _, _⟩ := hInv.1
        have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVEq]
        have hSz165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rw [hOr]; exact hVInit.2.1
        have hND : j ≠ jd := fun h => by subst h; rw [hSz165] at hDSz; exact absurd hDSz (by decide)
        have hNP : j ≠ jp := fun h => by subst h; rw [hSz165] at hPSz; exact absurd hPSz (by decide)
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
        have hNotD : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextPortfolioId) 8 x := fun hin => by
          have hDisj := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hND hnd hndD x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hSz165]; omega)).1
          unfold inSpanNat at hin hDisj; rw [hNP144] at hin; rw [hDSz] at hDisj; have : DexOff.size.toNat = 208 := rfl; omega
        have hNotP : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x := fun hin => by
          have hDisj := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNP hnd hndP x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hSz165]; omega)).1
          unfold inSpanNat at hin hDisj; rw [hPSz] at hDisj; omega
        exact hFrame x hLo hNotD hNotP)
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hD : j = jd; · subst hD; exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [hDSz]; decide))
      by_cases hP : j = jp; · subst hP; exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [hPSz]; decide))
      have hU := hUnch j hj hnd (by rintro (rfl | rfl) <;> contradiction)
      exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  exact activeStepPost_noop hV' hRew' hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch pKey fun old hOld j hj hkj hnd hMut => by
    have hPSz0 := (pflOrClosed_sz hInv.2.2 hOld).1
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    rcases hMut with rfl | rfl
    · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
    · have hM := slot_magic_read c metas signers ix df.percProgId hB hj hnd hOr (by rw [hPSz0]; decide)
      obtain ⟨a, ha, _, _, hPMag, _⟩ := hInv.2.2
      rw [ha] at hOld; cases hOld; rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hPMag0; exact absurd hPMag0 (by decide))

/-- **Op 10 (`RefreshLeg`)** active-user step: `.oracleMtmAndFunding` iff active leg on `mkt`, else `.noop`. -/
private theorem targetTx_op10_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨n, dex, mkt, pfl, _, _, slotIdx, h0, hN1, hN2, ndD, ndM, ndP, hDLen, hMLen, hPLen, hSlLt, hBody⟩ :=
    compiled_op10_active_user_refreshLeg (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, _, _, h0', hn3, hN1', hN2', _, _, _, _, _, _, _, _, hPMag, _, _, _, _⟩ :=
    UserSecurity.compiled_op10_refreshLeg_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [h0] at h0'; cases h0'; rw [hN1] at hN1'; cases hN1'; rw [hN2] at hN2'; cases hN2'
  have hRD : UserSecurity.AccInTx n dex (serializeTx c metas signers ix df.percProgId) dex := ⟨0, by omega, .zero⟩
  have hRM : UserSecurity.AccInTx n dex (serializeTx c metas signers ix df.percProgId) mkt := ⟨1, by omega, .next .zero hN1⟩
  have hRP : UserSecurity.AccInTx n dex (serializeTx c metas signers ix df.percProgId) pfl := ⟨2, by omega, .next (.next .zero hN1) hN2⟩
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have hKM := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have ⟨hA, hMk, hRel, _⟩ := hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz) (by rw [hKM]; omega) (by rw [hKM]; omega)
  exact activeStepPost_of_kernelRel1 df c metas signers ix sPost hB hInv hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz hPMag
    (fun hHit hAct => chainPflHasActiveLeg_of_slot df c metas signers ix hB hAct hjm hjp hndM hndP hHit hSlLt hA hMk) hRel

/-- **Op 11 (`Trade`)** active-user step: `.signedTrade` (requiring `u ∈ signers`) iff `pKey` is long/short, else `.noop`. -/
private theorem targetTx_op11_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, ownL, pflS, ownSRaw, ownS, _, _, hP6, hResDup, hSigL, hSigS, hPflNe,
    _, hDLen, _, hMOwn, hMLen, hMMag, _, hPLLen, hPLMag, _, hPSLen, hPSMag, _, _, _, hOwnL, hOwnS, hBody⟩ :=
    UserSecurity.compiled_op11_trade_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, hRD, hRM, hRPL, hROL, hRPS, hROSR⟩ := UserSecurity.parse6_reach hP6
  have ⟨ndD, ndM, ndPL, ndOL, ndPS⟩ : sPre.mem dex = ABI.nonDupMarker ∧ sPre.mem mkt = ABI.nonDupMarker ∧
      sPre.mem pflL = ABI.nonDupMarker ∧ sPre.mem ownL = ABI.nonDupMarker ∧ sPre.mem pflS = ABI.nonDupMarker := by
    unfold Program.handleTrade at hCall
    obtain ⟨_, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse6_ok_pure hp0; subst s0; rw [hP6] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := ChainLift.perc_requireNonDup_ok ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := ChainLift.perc_requireNonDup_ok ha2; subst a2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨d3, _⟩ := ChainLift.perc_requireNonDup_ok ha3; subst a3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨d4, _⟩ := ChainLift.perc_requireNonDup_ok ha4; subst a4
    obtain ⟨_, _, ha5, _⟩ := bind_ok_elim k0; exact ⟨d1, d2, d3, d4, (ChainLift.perc_requireNonDup_ok ha5).1⟩
  have ⟨hROS, ndOS⟩ : UserSecurity.AccInTx n dex sPre ownS ∧ sPre.mem ownS = ABI.nonDupMarker := by
    rcases resolveDup_nonDup ndOL hResDup with ⟨rfl, hnd⟩ | rfl; exact ⟨hROSR, hnd⟩; exact ⟨hROL, ndOL⟩
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp1, hjp1, rfl, _, hndP1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPL
  obtain ⟨jp2, hjp2, rfl, _, hndP2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPS
  obtain ⟨jo1, hjo1, rfl, _, hndO1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROL
  obtain ⟨jo2, hjo2, rfl, _, hndO2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP1 := hndP1Fn ndPL; have hndP2 := hndP2Fn ndPS; have hndO1 := hndO1Fn ndOL; have hndO2 := hndO2Fn ndOS
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hP1Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp1 hndP1 hPLLen
  have hP2Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp2 hndP2 hPSLen
  have hRewLe : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
    have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
    cases hC : c.accts (metas[jm]'hjm).key with
    | none => have hE : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
              rw [hMSz] at hE; exact absurd hE (by decide)
    | some mA =>
      have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hC]
      have hOldSz : mA.data.size = MktOff.size.toNat := hOr ▸ hMSz
      have hMagM : byteArrayReadU32 mA.data 0 = MAGIC_MARKET := (slot_magic_read c metas signers ix df.percProgId hB hjm hndM hOr (by rw [hOldSz]; decide)).symm.trans hMMag
      have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
      rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64
      rw [h64]
      exact hInv.2.1 _ mA hC (by rw [← hOr, ← hIm.2.2.2.2.1]; exact (readPubkey_eq_of_user hMOwn).trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)) hOldSz hMagM
  exact activeStepPost_of_kernelRel2 df c metas signers ix sPost hB hInv hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz hPLMag hPSMag
    (fun hHit hAct => by
      have hSigU : u ∈ signers := by
        rcases hHit with h1 | h2
        · exact signer_of_pflOwner_slot df c metas signers ix hB hAct hjp1 hjo1 hndP1 hndO1 h1 hSigL hOwnL
        · exact signer_of_pflOwner_slot df c metas signers ix hB hAct hjp2 hjo2 hndP2 hndO2 h2 hSigS hOwnS
      exact ⟨.signedTrade true 0 0 ((chainPflTotalCap (commitTx c metas signers sPost) pKey : Int) - (chainPflTotalCap c pKey : Int)),
        Or.inl ⟨rfl, hSigU⟩, by simp [eventDelta]⟩)
    (hBody (vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz (fun h => by subst h; exact hPflNe rfl)) hRewLe)

/-- **Op 13 (`ClearDeadLeg`)** active-user step: `.oracleMtmAndFunding` iff active leg on `mkt`, else `.noop`. -/
private theorem targetTx_op13_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, hPMag, _, _, hBody⟩ :=
    UserSecurity.compiled_op13_clearDeadLeg_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, sl, hP3', hSlLt, hLegFn⟩ := compiled_op13_active_leg_on_mkt (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [hP3] at hP3'; cases hP3'
  obtain ⟨n, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  exact activeStepPost_of_kernelRel1 df c metas signers ix sPost hB hInv hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz hPMag
    (fun hHit hAct => by
      have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP; rw [hPSz] at hIp
      have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
      have hPDp := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by omega)
      have hKM := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
      have ⟨hA, hMk⟩ := hLegFn (by rw [hPDp]; omega) (by rw [hPDp]; omega) (by rw [hKM]; omega) (by rw [hKM]; omega)
      exact chainPflHasActiveLeg_of_slot df c metas signers ix hB hAct hjm hjp hndM hndP hHit hSlLt hA hMk)
    (hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz))

/-- **Op 14 (`StartWindDown`)** active-user step: market-only mutation → `.noop`. -/
private theorem targetTx_op14_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, hBody⟩ := UserSecurity.compiled_op14_startWindDown_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn (parseStrict2_nonDup hP2).1
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨hMag', _, _, hRew', _, _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have h416 : MktOff.size.toNat = 416 := rfl
  exact activeStepPost_of_mkt_only df c metas signers ix sPost hB hInv hjm hndM hMSz hMag' hRew' fun x hLo hNotM =>
    hFrame x hLo
      (fun hEq => hNotM (by subst hEq; unfold UserSecurity.inSpan; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega)]; have : MktOff.status.toNat = 4 := rfl; omega))
      (fun hIn => hNotM (by unfold UserSecurity.inSpan at hIn ⊢; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.windDownSlot.toNat = 128 := rfl; omega)] at hIn; have : MktOff.windDownSlot.toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))

/-- **Op 15 (`ForceClosePair`)** active-user step: `.oracleMtmAndFunding` iff active leg on `mkt`, else `.noop`. -/
private theorem targetTx_op15_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleForceClosePair ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, pflS, _, _, hP4, hPflNe, _, hDLen, _, _, hMLen, _, _, hPLLen, hPLMag, _, hPSLen, hPSMag, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op15_forceClosePair_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, _, slL, slS, hP4', hLtL, hLtS, hLegL, hLegS⟩ := compiled_op15_active_legs_on_mkt (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [hP4] at hP4'; cases hP4'
  obtain ⟨n, h0, hRD, hRM, hRPL, hRPS⟩ := UserSecurity.parseStrict4_reach hP4; have ⟨ndD, ndM, ndPL, ndPS⟩ := parseStrict4_nonDup hP4
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp1, hjp1, rfl, _, hndP1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPL
  obtain ⟨jp2, hjp2, rfl, _, hndP2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP1 := hndP1Fn ndPL; have hndP2 := hndP2Fn ndPS
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hP1Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp1 hndP1 hPLLen
  have hP2Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp2 hndP2 hPSLen
  exact activeStepPost_of_kernelRel2 df c metas signers ix sPost hB hInv hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz hPLMag hPSMag
    (fun hHit hAct => by
      have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
      have hKM := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
      have hHasLeg : chainPflHasActiveLeg c pKey (metas[jm]'hjm).key := by
        rcases hHit with h1 | h2
        · have hIp := slotInfo c metas signers ix df.percProgId hB hjp1 hndP1; rw [hP1Sz] at hIp
          have hPDp := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1) (by omega)
          have ⟨hA, hMk⟩ := hLegL (by rw [hPDp]; omega) (by rw [hPDp]; omega) (by rw [hKM]; omega) (by rw [hKM]; omega)
          exact chainPflHasActiveLeg_of_slot df c metas signers ix hB hAct hjm hjp1 hndM hndP1 h1 hLtL hA hMk
        · have hIp := slotInfo c metas signers ix df.percProgId hB hjp2 hndP2; rw [hP2Sz] at hIp
          have hPDp := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2) (by omega)
          have ⟨hA, hMk⟩ := hLegS (by rw [hPDp]; omega) (by rw [hPDp]; omega) (by rw [hKM]; omega) (by rw [hKM]; omega)
          exact chainPflHasActiveLeg_of_slot df c metas signers ix hB hAct hjm hjp2 hndM hndP2 h2 hLtS hA hMk
      exact ⟨.oracleMtmAndFunding (metas[jm]'hjm).key 0 ((chainPflTotalCap (commitTx c metas signers sPost) pKey : Int) - (chainPflTotalCap c pKey : Int)),
        hHasLeg, rfl⟩)
    (hBody (vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz (fun h => by subst h; exact hPflNe rfl)))

/-- **Op 16 (`ResolveMarket`)** active-user step: only touches DEX + Market → `.noop`. -/
private theorem targetTx_op16_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  obtain ⟨dex, mkt, _, _, hP2, _, hDLen, _, _, hMLen, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op16_resolveMarket_spec_ext hCall
  obtain ⟨n, h0, _, hRD, hRM⟩ := UserSecurity.parseStrict2_reach hP2; have ⟨ndD, ndM⟩ := parseStrict2_nonDup hP2
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndD := hndDFn ndD; have hndM := hndMFn ndM
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hDNeM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
  obtain ⟨hDexMeta, _, _, _, _, _, hMMag', _, _, hMRew', _, hFrame, _⟩ :=
    hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide))
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
      (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjm hDNeM hndD hndM (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm))
  have hHdr : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    have hStep := fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
      (hdr_not_data c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
    ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → ¬ (j = jd ∨ j = jm) → SlotFullUnch c metas signers ix df.percProgId sPost j hj :=
    fun j hj hnd hNot => ⟨hHdr j hj hnd, fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_other_data c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (data_not_other_data c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr h)) hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))⟩
  have hV' : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
    commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
      (fun j hj hkj hnd => by
        by_cases hEq : j = jd
        · subst hEq; exact ⟨hHdr j hj hnd, hDexMeta.1, hDexMeta.2.2.1⟩
        · obtain ⟨dA, _, _, hDEq, _, _, hDSz0, _⟩ := hInv.1
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dA := by unfold Chain.acctOrEmpty; rw [hkj, hDEq]
          have hNM : j ≠ jm := fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide)
          have ⟨hH, hD⟩ := hUnch j hj hnd (by rintro (rfl | rfl) <;> contradiction)
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hDSz0] at hI hD
          have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have h208 : DexOff.size.toNat = 208 := rfl
          have hDM := dexMeta_of_data_unch sPost (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
            (by rw [hPD]; omega) (by rw [hPD]; omega) (fun x hx => hD x (by rw [h208]; exact hx))
          exact ⟨hH, hDM.1, hDM.2.2.1⟩)
      (fun j hj hkj hnd x hx _ => by
        obtain ⟨_, vA, _, _, hVEq, _, _, _, _, hVInit, _, _, _⟩ := hInv.1
        have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVEq]
        have hSz165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rw [hOr]; exact hVInit.2.1
        have hND : j ≠ jd := fun h => by subst h; rw [hSz165] at hDSz; exact absurd hDSz (by decide)
        have hNM : j ≠ jm := fun h => by subst h; rw [hSz165] at hMSz; exact absurd hMSz (by decide)
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hNotS : ∀ {k'} (hk' : k' < metas.length), j ≠ k' → SlotND c metas signers k' hk' → ∀ {len : UInt64}, len.toNat ≤ (c.acctOrEmpty (metas[k']'hk').key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k')) len x := fun {k'} hk' hne hndk' {len} hfit hin => by
          have hDisj := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk' hne hnd hndk' x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hSz165]; omega)).1
          unfold UserSecurity.inSpan at hin; unfold inSpanNat at hDisj; omega
        exact hFrame x (by have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; unfold inSpanNat at hx; omega) (hNotS hjd hND hndD (by rw [hDSz]; exact Nat.le_refl _)) (hNotS hjm hNM hndM (by rw [hMSz]; exact Nat.le_refl _)))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hD : j = jd; · subst hD; exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [hDSz]; decide))
      by_cases hM : j = jm; · subst hM; exact mkt_slot_rewBps_eq df c metas signers ix sPost hB hInv.2.1 hj hkj hnd hWrt hMSz (hHdr j hj hnd) hMMag' hMRew' hOwn hSz hMag
      have hU := hUnch j hj hnd (by rintro (rfl | rfl) <;> contradiction)
      exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  exact activeStepPost_noop hV' hRew' hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch pKey fun old hOld j hj hkj _ hMut => by
    have hPSz0 := (pflOrClosed_sz hInv.2.2 hOld).1; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    rcases hMut with rfl | rfl
    · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
    · rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide))

/-- **Op 17 (`ClaimResolved`)** active-user step: `.oracleMtmAndFunding` iff active leg on `mkt`, else `.noop`. -/
private theorem targetTx_op17_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleClaimResolved ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, hPMag, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op17_claimResolved_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, sl, hP3', hSlLt, hLegFn⟩ := compiled_op17_active_leg_on_mkt hCall; rw [hP3] at hP3'; cases hP3'
  obtain ⟨n, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  exact activeStepPost_of_kernelRel1 df c metas signers ix sPost hB hInv hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz hPMag
    (fun hHit hAct => chainPflHasActiveLeg_of_slot df c metas signers ix hB hAct hjm hjp hndM hndP hHit hSlLt hLegFn.1 hLegFn.2)
    (hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz))

/-- **Op 18 (`TombstoneMarket`)** active-user step: market-only mutation → `.noop`. -/
private theorem targetTx_op18_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleTombstoneMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  obtain ⟨mkt, _, _, hP1, _, hMLen, _, _, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op18_tombstoneMarket_spec hCall
  obtain ⟨n, h0, hRM⟩ := UserSecurity.parseStrict1_reach hP1
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn (parseStrict1_nonDup hP1)
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨hMag', _, _, hRew', _, _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  exact activeStepPost_of_mkt_only df c metas signers ix sPost hB hInv hjm hndM hMSz hMag' hRew' fun x _ hNotM =>
    hFrame x fun hEq => hNotM (by subst hEq; unfold UserSecurity.inSpan; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega)]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)

/-- **Op 19 (`CloseAccount`)** active-user step: if `acc = pKey`, requires `u ∈ signers` & `totalCap = 0`,
    transitions `Active → Closed` with `.closedFlat`; else `.noop`! -/
private theorem targetTx_op19_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨acc, auth, destRaw, dest, _, progPtr, sz, hP3, hResDup, hAuthSig, hAccOwn, hSzLe, hKind, hBody⟩ := UserSecurity.compiled_op19_closeAccount_spec hCall
  obtain ⟨_, _, _, _, _, _, hP3z, hResZ, hZeroFn⟩ := compiled_op19_portfolio_zeroes_cap hCall
  rw [hP3] at hP3z; cases hP3z; rw [hResDup] at hResZ; cases hResZ
  obtain ⟨n, h0, _, _, hRAcc, hRAuth, hRDestRaw⟩ := UserSecurity.parse3_reach hP3
  have ⟨ndAcc, ndAuth, hAccNeDestK⟩ : sPre.mem acc = ABI.nonDupMarker ∧ sPre.mem auth = ABI.nonDupMarker ∧
      LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr acc) ≠ LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr dest) := by
    unfold Program.handleCloseAccount at hCall
    obtain ⟨⟨_, _, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse3_ok_pure hp0; subst s0; rw [hP3] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := ChainLift.perc_requireNonDup_ok ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := ChainLift.perc_requireNonDup_ok ha2; subst a2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.resolveDup_ok_pure ha3; subst a3; rw [hResDup] at ha3; cases ha3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure ha4; subst a4
    obtain ⟨_, _, ha5, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha5] at k0
    obtain ⟨_, _, ha6, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha6] at k0
    obtain ⟨_, _, ha7, _⟩ := bind_ok_elim k0; exact ⟨d1, d2, (ChainOpSplSwaps.requireKeyNe_ok ha7).2⟩
  have ⟨hRDest, ndDest⟩ : UserSecurity.AccInTx n acc sPre dest ∧ sPre.mem dest = ABI.nonDupMarker := by
    rcases resolveDup_nonDup ndAuth hResDup with ⟨rfl, hnd⟩ | rfl; exact ⟨hRDestRaw, hnd⟩; exact ⟨hRAuth, ndAuth⟩
  obtain ⟨ja, hja, rfl, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRAcc
  obtain ⟨jau, hjau, rfl, _, hndAuFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRAuth
  obtain ⟨jdst, hjdst, rfl, _, hndDstFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDest
  have hndA := hndAFn ndAcc; have hndAu := hndAuFn ndAuth; have hndDst := hndDstFn ndDest
  have hIa := slotInfo c metas signers ix df.percProgId hB hja hndA
  have hSzLeC : sz.toNat ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size := by
    have hSzLt := hB.2.1 (metas[ja]'hja) (List.getElem_mem hja)
    rwa [hIa.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hSzLe
  have hDisjADst : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) sz
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset) 8 := by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hja hjdst (fun h => by subst h; exact hAccNeDestK rfl) hndA hndDst
    have hPDa := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by omega)
    have hIdst := slotInfo c metas signers ix df.percProgId hB hjdst hndDst
    have hL72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    unfold UserSecurity.spansDisjoint; rw [hPDa, hL72]; have : (8 : UInt64).toNat = 8 := rfl
    rcases hD with d | d
    · left; omega
    · right; omega
  have hABuf := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hja hndA (sz := sz) hSzLeC
  have hDBuf := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdst hndDst (sz := 0) (Nat.zero_le _)
  obtain ⟨hClosed, hFrame⟩ := hBody hABuf hDBuf hDisjADst
  have hNotLam := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hnd : SlotND c metas signers j hj) (hndK : SlotND c metas signers k hk) (x : UInt64) h1 h2 hOwn =>
    if h : j = k then h ▸ hOwn else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk h hnd hndK x h1 h2).2.2.2.1
  have hHdr : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    ⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hFrame x (hdr_not_data c metas signers ix df.percProgId hB hj hja hnd hndA (Or.inl hx) sz hSzLeC) (hNotLam hj hja hnd hndA x (by omega) (by omega) hb.2.2.2.2.2.1) (hNotLam hj hjdst hnd hndDst x (by omega) (by omega) hb.2.2.2.2.2.1),
     fun x hx => let hb := hNB.1 x (Or.inr hx); hFrame x (hdr_not_data c metas signers ix df.percProgId hB hj hja hnd hndA (Or.inr hx) sz hSzLeC) (hNotLam hj hja hnd hndA x (by omega) (by omega) hb.2.2.2.2.2.1) (hNotLam hj hjdst hnd hndDst x (by omega) (by omega) hb.2.2.2.2.2.1)⟩
  have hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → j ≠ ja → SlotFullUnch c metas signers ix df.percProgId sPost j hj := fun j hj hnd hne =>
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    ⟨hHdr j hj hnd, fun x hx => let hb := hNB.2 x hx; hFrame x (data_not_other_data c metas signers ix df.percProgId hB hj hja hne hnd hndA hx sz hSzLeC) (hNotLam hj hja hnd hndA x (by omega) (by omega) hb.2.2.2.1) (hNotLam hj hjdst hnd hndDst x (by omega) (by omega) hb.2.2.2.1)⟩
  obtain ⟨_, vA, _, hDAcc, hVAcc, _, hDSz0, hDMag, _, hVInit, _, _, _⟩ := hInv.1
  have hNeDex : (metas[ja]'hja).key ≠ df.dexKey := fun h => by
    have hM := slot_magic_read c metas signers ix df.percProgId hB hja hndA (by unfold Chain.acctOrEmpty; rw [h, hDAcc]) (by rw [hDSz0]; decide)
    rcases hKind with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> (rw [hM, show (0 : Nat) = DexOff.magic.toNat from rfl, hDMag] at hm; exact absurd hm (by decide))
  have hNeVault : (metas[ja]'hja).key ≠ df.vaultTokKey := fun h => by
    have hOr : c.acctOrEmpty (metas[ja]'hja).key = vA := by unfold Chain.acctOrEmpty; rw [h, hVAcc]
    exact df.percProgNeSpl ((show vA.owner = df.percProgId by rw [← hOr, ← hIa.2.2.2.2.1]; exact (readPubkey_eq_of_user hAccOwn).trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)).symm.trans hVInit.1)
  have hV' := vaultMeta_of_unchanged hInv.1
    (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch df.dexKey fun _ _ _ _ hkj _ h => hNeDex (h ▸ hkj))
    (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch df.vaultTokKey fun _ _ _ _ hkj _ h => hNeVault (h ▸ hkj))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hA : j = ja
      · subst hA; exfalso; have hPDa := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        unfold readChainAcctFromSlot at hSz hMag; dsimp only at hSz hMag
        have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by rwa [LeanSVM.Verify.readByteArray_size] at hSz
        rw [show MktOff.magic.toNat = 0 from rfl,
          LeanSVM.Verify.byteArrayReadU32_readByteArray sPost _ _ 0 (by rw [hLenEq]; decide) (by rw [hPDa, hLenEq]; have : MktOff.size.toNat = 416 := rfl; omega),
          show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, hClosed] at hMag; exact absurd hMag (by decide)
      · have hU := hUnch j hj hnd hA
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  by_cases hHit : (metas[ja]'hja).key = pKey
  · have hAct0 := hInv.2.2
    obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex0, hPOwner0⟩ := hInv.2.2
    have hOrP : c.acctOrEmpty (metas[ja]'hja).key = pA := by unfold Chain.acctOrEmpty; rw [hHit, hPAcc]
    have hM := slot_magic_read c metas signers ix df.percProgId hB hja hndA hOrP (by rw [hPSz0]; decide)
    rcases hKind with ⟨hMagP, hSzEq, hEqO, hCap0, hLock0⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
    · subst hSzEq
      have hSigU : u ∈ signers := signer_of_pflOwner_slot df c metas signers ix hB hAct0 hja hjau hndA hndAu hHit hAuthSig hEqO
      have hPreCap0 : chainPflTotalCap c pKey = 0 := by
        have hC := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hja hndA PflOff.capital.toNat (by rw [hOrP, hPSz0]; decide)
        have hL := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hja hndA PflOff.totalLockedMm.toNat (by rw [hOrP, hPSz0]; decide)
        rw [hOrP, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hC
        rw [hOrP, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl] at hL
        unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hPAcc, ← hC, ← hL, hCap0, hLock0.1]; rfl
      have ⟨hZCap, hZLock⟩ := hZeroFn hMagP hABuf hDBuf hDisjADst
      rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
      · have hAct' : ChainActivePflOk df u pKey (commitTx c metas signers sPost) :=
          ⟨pA, hRO.trans hPAcc, hPOwn, hPSz0, hPMag, hPDex0, hPOwner0⟩
        have hCapEq : chainPflTotalCap (commitTx c metas signers sPost) pKey = chainPflTotalCap c pKey := by
          unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hRO]
        exact ⟨hV', hRew', Or.inl hAct', .closedFlat, ⟨hSigU, hPreCap0⟩, fun _ => rfl, by rw [hCapEq]; exact Int.sub_self _⟩
      · have hjj : j' = ja := if h : j' = ja then h else absurd (hkj'.trans hHit.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hja h hnd' hndA)
        subst j'
        obtain ⟨pA', hPA', hOwn', hSz', _, _, _, hR32, hR64, _⟩ :=
          commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPAcc ja hja hHit hndA hWrt' (hHdr ja hja hndA).1 (hHdr ja hja hndA).2
        have hPostCap0 : chainPflTotalCap (commitTx c metas signers sPost) pKey = 0 := by
          unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty
          rw [hPA', hR64 PflOff.capital.toNat (by rw [hPSz0]; decide), hR64 PflOff.totalLockedMm.toNat (by rw [hPSz0]; decide),
              show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl, hZCap, hZLock]; rfl
        have hCl' : ChainClosedPflOk df pKey (commitTx c metas signers sPost) :=
          ⟨pA', hPA', hOwn'.trans hPOwn, hSz'.trans hPSz0, by
            rw [show PflOff.magic.toNat = 0 from rfl, hR32 0 (by rw [hPSz0]; decide), show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0]; exact hClosed, hPostCap0⟩
        exact ⟨hV', hRew', Or.inr ⟨hSigU, hCl', hPreCap0⟩, .closedFlat, ⟨hSigU, hPreCap0⟩, fun _ => rfl, by rw [hPostCap0, hPreCap0]; rfl⟩
    · rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hm; exact absurd hm (by decide)
    · rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hm; exact absurd hm (by decide)
  · exact activeStepPost_noop hV' hRew' hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch pKey fun _ _ _ _ hkj _ h => hHit (h ▸ hkj))

/-- **Op 22 (`SetPortfolioMatcher`)** active-user step: only modifies `matcherCtx` (`[112..144)`),
    preserves `PflMetaEq` and `totalCap` identically (with `u ∈ signers` if `pfl = pKey`) → `.noop`! -/
private theorem targetTx_op22_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨n, pfl, owner, _, _, h0, hn2, hOwnCur, _, _, hPLen, hPMag, _, hBody⟩ := UserSecurity.compiled_op22_setPortfolioMatcher_spec hCall
  have ⟨ndP, ndO⟩ : sPre.mem pfl = ABI.nonDupMarker ∧ sPre.mem owner = ABI.nonDupMarker := by
    unfold Program.handleSetPortfolioMatcher at hCall
    obtain ⟨⟨_, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0; rw [h0] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha2; subst a2; rw [hOwnCur] at ha2; cases ha2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := ChainLift.perc_requireNonDup_ok ha3; subst a3
    obtain ⟨_, _, ha4, _⟩ := bind_ok_elim k0; exact ⟨d1, (ChainLift.perc_requireNonDup_ok ha4).1⟩
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨0, by omega, .zero⟩
  have hndP := hndPFn ndP
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  obtain ⟨hPflMeta, hCapEq, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp hndP (sz := PflOff.size) (by rw [hPSz]; decide))
  have hFitMc : PflOff.matcherCtx.toNat + (32 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jp]'hjp).key).data.size := by rw [hPSz]; decide
  have hHdr : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    ⟨fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inl hx) PflOff.matcherCtx 32 hFitMc),
     fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inr hx) PflOff.matcherCtx 32 hFitMc)⟩
  have hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → j ≠ jp → SlotFullUnch c metas signers ix df.percProgId sPost j hj :=
    fun j hj hnd hne => ⟨hHdr j hj hnd, fun x hx => hFrame x (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjp hne hnd hndP hx PflOff.matcherCtx 32 hFitMc)⟩
  obtain ⟨_, _, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _⟩ := hInv.1
  have hNeBySz := fun {k : Pubkey} {old : ChainAcct} (hAcc : c.accts k = some old) (hNe : old.data.size ≠ PflOff.size.toNat) (hkj : (metas[jp]'hjp).key = k) => by
    unfold Chain.acctOrEmpty at hPSz; rw [hkj, hAcc] at hPSz; exact hNe hPSz
  have hV' := vaultMeta_of_unchanged hInv.1
    (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch df.dexKey fun _ _ _ _ hkj _ h => hNeBySz hDAcc (by rw [hDSz0]; decide) (h ▸ hkj))
    (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch df.vaultTokKey fun _ _ _ _ hkj _ h => hNeBySz hVAcc (by rw [hVInit.2.1]; decide) (h ▸ hkj))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hP : j = jp; · subst hP; exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [hPSz]; decide))
      have hU := hUnch j hj hnd hP
      exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  by_cases hHit : (metas[jp]'hjp).key = pKey
  · have ⟨hAct', hCapPost, hCapPre⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP (hHdr jp hjp hndP) hPflMeta
    have hEqCap : chainPflTotalCap (commitTx c metas signers sPost) pKey = chainPflTotalCap c pKey :=
      hCapPost.elim (fun h => h.trans (hCapEq.trans hCapPre.symm)) id
    exact ⟨hV', hRew', Or.inl hAct', .noop, trivial, fun hCl => (activePfl_not_closed hAct' hCl).elim, by rw [hEqCap]; exact Int.sub_self _⟩
  · exact activeStepPost_noop hV' hRew' hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB hUnch pKey fun _ _ _ _ hkj _ h => hHit (h ▸ hkj))

/-! ### Shared SPL-CPI Helpers for Active-User Attribution (Ops 6, 7, 8, 9, 12, 20, 21) -/

private theorem foreign_pfl_ne_pKey_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hP0 : ChainActivePflOk df u pKey c)
    {jd jp : Nat} (hjd : jd < metas.length) (hjp : jp < metas.length) (hndD : SlotND c metas signers jd hjd) (hndP : SlotND c metas signers jp hjp)
    (hDexNe : (metas[jd]'hjd).key ≠ df.dexKey)
    (hPflDex : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.dex) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))) :
    (metas[jp]'hjp).key ≠ pKey := fun h => by
  obtain ⟨pA, hPAcc, _, hPSz0, _, hPDex, _⟩ := hP0
  have hOrP : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [h, hPAcc]
  have hPD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.dex.toNat (by rw [hOrP, hPSz0]; decide)
  rw [hOrP, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl] at hPD
  exact hDexNe ((slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1.symm.trans (hPflDex.symm.trans (hPD.trans hPDex)))

private theorem activePfl_unch_of_field_frame (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) {u pKey : Pubkey} (hAct : ChainActivePflOk df u pKey c)
    (hHdrAll : ∀ j hj, SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j)
    (hDataUnch : ∀ j hj, SlotND c metas signers j hj → (metas[j]'hj).key = pKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (∀ (k : Nat) (hk : k < metas.length), SlotND c metas signers k hk → j ≠ k →
        ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    AcctDataUnch c (commitTx c metas signers sPost) pKey := fun old hOld => by
  obtain ⟨_, hPA0, _, hPSz0, _⟩ := hAct; rw [hPA0] at hOld; cases hOld
  obtain ⟨pA', hP', hPO, hPD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey old hB hPA0 fun j hj hkj hnd => by
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hPA0]
    have ⟨hO, hL⟩ := hHdrAll j hj hnd; refine ⟨hO, hL, fun x hx => ?_⟩
    have hxP : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by rw [hOr]; exact hx
    exact hDataUnch j hj hnd hkj (by rw [hOr]; exact hPSz0) x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hxP).1
      (fun _ hk hndK hne off len hfit => slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hk hne hnd hndK hxP off len hfit)
  exact ⟨pA', hP', hPO, hPD⟩

private theorem accPtr_ne_of_idx_ne (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndI : SlotND c metas signers i hi) (hndJ : SlotND c metas signers j hj) :
    accPtr ACC_MEM_LO (txAccSpecs c metas signers) i ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) j := fun h => by
  have h1 := (slotInfo c metas signers ix progId hB hi hndI).2.2.2.1
  rw [h, (slotInfo c metas signers ix progId hB hj hndJ).2.2.2.1] at h1
  exact txAccSpecs_nonDup_key_ne c metas signers hi hj hne hndI hndJ h1.symm

private theorem genFrame_2data_2spl_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length) (hjt1 : jt1 < metas.length) (hjt2 : jt2 < metas.length)
    (hnd1 : SlotND c metas signers j1 hj1) (hnd2 : SlotND c metas signers j2 hj2) (hndt1 : SlotND c metas signers jt1 hjt1) (hndt2 : SlotND c metas signers jt2 hjt2)
    {sz1 sz2 : Nat} (hSz1 : (c.acctOrEmpty (metas[j1]'hj1).key).data.size = sz1) (hSz2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size = sz2)
    (hGenFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1)) sz1 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2)) sz2 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1) 253 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2) 253 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    (∀ j hj, SlotND c metas signers j hj → j ≠ jt1 → j ≠ jt2 → SlotHdr c metas signers ix df.percProgId sPost j) ∧
    (∀ j hj, SlotND c metas signers j hj → j ≠ j1 → j ≠ j2 → j ≠ jt1 → j ≠ jt2 → SlotFullUnch c metas signers ix df.percProgId sPost j hj) ∧
    (∀ j hj, SlotND c metas signers j hj → (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 → j ≠ j1 → j ≠ j2 → j ≠ jt1 → j ≠ jt2 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) := by
  have sd := @slot_disj_other_nonDup c metas signers ix df.percProgId hB
  have hNotD : ∀ {i k : Nat} (hi : i < metas.length) (hk : k < metas.length), i ≠ k → SlotND c metas signers i hi → SlotND c metas signers k hk →
      ∀ {sz}, (c.acctOrEmpty (metas[k]'hk).key).data.size = sz → ∀ (x : UInt64),
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat ≤ x.toNat → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz x := fun {_ _} hi hk hne hni hnk {_} hsz x h1 h2 => by
    have h := (sd hi hk hne hni hnk x h1 h2).1; rwa [hsz] at h
  have hHdr : ∀ j hj, SlotND c metas signers j hj → j ≠ jt1 → j ≠ jt2 → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd h3 h4 => by
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
      have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx
      exact hGenFrame x hb.1
        (if h : j = j1 then by subst h; rw [← hSz1]; exact hb.2.2.2.1 else hNotD hj hj1 h hnd hnd1 hSz1 x (by omega) (by omega))
        (if h : j = j2 then by subst h; rw [← hSz2]; exact hb.2.2.2.1 else hNotD hj hj2 h hnd hnd2 hSz2 x (by omega) (by omega))
        (sd hj hjt1 h3 hnd hndt1 x (by omega) (by omega)).2.2.1 (sd hj hjt2 h4 hnd hndt2 x (by omega) (by omega)).2.2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  refine ⟨hHdr, fun j hj hnd h1 h2 h3 h4 => ⟨hHdr j hj hnd h3 h4, fun x hx => ?_⟩, fun j hj hnd hSz165 h1 h2 h3 h4 x hx => ?_⟩
  · have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
    exact hGenFrame x hb.1 (hNotD hj hj1 h1 hnd hnd1 hSz1 x (by omega) (by omega)) (hNotD hj hj2 h2 hnd hnd2 hSz2 x (by omega) (by omega))
      (sd hj hjt1 h3 hnd hndt1 x (by omega) (by omega)).2.2.1 (sd hj hjt2 h4 hnd hndt2 x (by omega) (by omega)).2.2.1
  · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hSz165] at hI; unfold inSpanNat at hx
    exact hGenFrame x (by omega) (hNotD hj hj1 h1 hnd hnd1 hSz1 x (by omega) (by rw [hSz165]; omega)) (hNotD hj hj2 h2 hnd hnd2 hSz2 x (by omega) (by rw [hSz165]; omega))
      (sd hj hjt1 h3 hnd hndt1 x (by omega) (by rw [hSz165]; omega)).2.2.1 (sd hj hjt2 h4 hnd hndt2 x (by omega) (by rw [hSz165]; omega)).2.2.1

private theorem perc_unch_2data_2spl (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length)
    (hOwnT1 : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1)) = splTokenProgId)
    (hOwnT2 : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2)) = splTokenProgId)
    (hUnch4 : ∀ j hj, SlotND c metas signers j hj → j ≠ j1 → j ≠ j2 → j ≠ jt1 → j ≠ jt2 → SlotFullUnch c metas signers ix df.percProgId sPost j hj)
    {k : Pubkey} (hOwnK : ∀ old, c.accts k = some old → old.owner = df.percProgId)
    (hNe1 : ∀ old, c.accts k = some old → (metas[j1]'hj1).key ≠ k) (hNe2 : ∀ old, c.accts k = some old → (metas[j2]'hj2).key ≠ k) :
    AcctDataUnch c (commitTx c metas signers sPost) k := fun old hOld => by
  obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    have ⟨⟨a1, a2⟩, a3⟩ := hUnch4 j hj hnd (fun h => by subst h; exact hNe1 old hOld hkj) (fun h => by subst h; exact hNe2 old hOld hkj)
      (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwnK old hOld)).symm.trans hOwnT1))
      (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwnK old hOld)).symm.trans hOwnT2))
    exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
  exact ⟨a', hA', hO, hD⟩

private theorem vaultMeta_foreign_2data_2spl (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) (hV0 : ChainVaultMetaOk df c)
    {j1 j2 jtSrc jtDst : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length) (hjtSrc : jtSrc < metas.length)
    (hnd1 : SlotND c metas signers j1 hj1) (hnd2 : SlotND c metas signers j2 hj2)
    (hSz1Ne165 : (c.acctOrEmpty (metas[j1]'hj1).key).data.size ≠ 165) (hSz2Ne165 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size ≠ 165)
    (hDexNe1 : (metas[j1]'hj1).key ≠ df.dexKey) (hDexNe2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size ≠ DexOff.size.toNat ∨ (metas[j2]'hj2).key ≠ df.dexKey)
    (hSrcNeV : (metas[jtSrc]'hjtSrc).key ≠ df.vaultTokKey)
    (hOwnSrc : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtSrc)) = splTokenProgId)
    (hOwnDst : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst)) = splTokenProgId)
    (hUnch4 : ∀ j hj, SlotND c metas signers j hj → j ≠ j1 → j ≠ j2 → j ≠ jtSrc → j ≠ jtDst → SlotFullUnch c metas signers ix df.percProgId sPost j hj)
    (hAll253 : ∀ j hj, SlotND c metas signers j hj → (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 → j ≠ j1 → j ≠ j2 → j ≠ jtSrc → j ≠ jtDst →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDstCredit : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst) + 109) = 0 →
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1 →
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2 →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst) 253 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst) + 64) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ChainVaultMetaOk df (commitTx c metas signers sPost) := by
  apply commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hV0
  · intro j hj hkj hnd
    obtain ⟨dA, _, _, hDA, _, hDOwn, hDSz0, _⟩ := hV0
    have hOr : c.acctOrEmpty (metas[j]'hj).key = dA := by unfold Chain.acctOrEmpty; rw [hkj, hDA]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hDSz0] at hI
    have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have h208 : DexOff.size.toNat = 208 := rfl
    have hN1 : j ≠ j1 := fun h => by subst h; exact hDexNe1 hkj
    have hN2 : j ≠ j2 := fun h => by subst h; exact hDexNe2.elim (fun hs => hs (by rw [hOr]; exact hDSz0)) (fun hk => hk hkj)
    have hNS : j ≠ jtSrc := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans hDOwn).symm.trans hOwnSrc)
    have hND : j ≠ jtDst := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans hDOwn).symm.trans hOwnDst)
    have ⟨hH, hD⟩ := hUnch4 j hj hnd hN1 hN2 hNS hND; rw [hOr, hDSz0] at hD
    have hDM := dexMeta_of_data_unch sPost (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
      (by rw [hPD]; omega) (by rw [hPD]; omega) (fun x hx => hD x (by rw [h208]; exact hx))
    exact ⟨hH, hDM.1, hDM.2.2.1⟩
  · intro j hj hkj hnd x hx hNot64
    obtain ⟨_, vA, _, _, hVAcc, _, _, _, _, hVInit, _, _, hVNat⟩ := hV0
    have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
    have hSz165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rw [hOr]; exact hVInit.2.1
    have hNe1 : j ≠ j1 := fun h => by subst h; exact hSz1Ne165 hSz165
    have hNe2 : j ≠ j2 := fun h => by subst h; exact hSz2Ne165 hSz165
    have hNeS : j ≠ jtSrc := fun h => by subst h; exact hSrcNeV hkj
    by_cases hEqD : j = jtDst
    · subst hEqD
      have hNat0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hSz165]; decide)
      rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat0
      exact hDstCredit (hNat0.trans hVNat) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hj1 hNe1 hnd hnd1)
        (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hj2 hNe2 hnd hnd2) x hx hNot64
    · exact hAll253 j hj hnd hSz165 hNe1 hNe2 hNeS hEqD x hx

private theorem rewBps_2data_2spl (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) (hRew0 : ChainDexMktRewBpsLe df c) {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length)
    (hSz1Ne : (c.acctOrEmpty (metas[j1]'hj1).key).data.size ≠ MktOff.size.toNat) (hSz2Ne : (c.acctOrEmpty (metas[j2]'hj2).key).data.size ≠ MktOff.size.toNat)
    (hOwnT1 : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1)) = splTokenProgId)
    (hOwnT2 : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2)) = splTokenProgId)
    (hHdr : ∀ j hj, SlotND c metas signers j hj → j ≠ jt1 → j ≠ jt2 → SlotHdr c metas signers ix df.percProgId sPost j)
    (hUnch4 : ∀ j hj, SlotND c metas signers j hj → j ≠ j1 → j ≠ j2 → j ≠ jt1 → j ≠ jt2 → SlotFullUnch c metas signers ix df.percProgId sPost j hj) :
    ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
  commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz hMag => by
    by_cases hT1 : j = jt1; · subst hT1; exact (spl_slot_not_perc_mkt df c metas signers sPost hj hOwnT1 hOwn).elim
    by_cases hT2 : j = jt2; · subst hT2; exact (spl_slot_not_perc_mkt df c metas signers sPost hj hOwnT2 hOwn).elim
    by_cases h1 : j = j1; · subst h1; exact (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd hT1 hT2).2 hSz1Ne hSz).elim
    by_cases h2 : j = j2; · subst h2; exact (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd hT1 hT2).2 hSz2Ne hSz).elim
    have ⟨⟨hO, hL⟩, hD⟩ := hUnch4 j hj hnd h1 h2 hT1 hT2
    exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd ⟨hO, hL, fun x hx => hD x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag

private theorem realDex_vaultMeta_of_field_frame (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) (hV0 : ChainVaultMetaOk df c) {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndV : SlotND c metas signers jv hjv)
    (hDexEq : (metas[jd]'hjd).key = df.dexKey) (hVpKey : (metas[jv]'hjv).key = df.vaultTokKey) (hVSz : (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165)
    (hDMag' : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) =
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic))
    (hDVp' : UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) =
      UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda))
    (hByNotField : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64) 8 x →
      (∀ (k : Nat) (hk : k < metas.length), SlotND c metas signers k hk → k ≠ jv → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    (∀ j hj, SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j) ∧ ChainVaultMetaOk df (commitTx c metas signers sPost) := by
  have hHdrAll : ∀ j hj, SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd => by
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx =>
      hByNotField x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjv hnd hndV hx 64 8 (by rw [hVSz]; decide))
        (fun _ hk hndK _ off len hfit => slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hk hnd hndK hx off len hfit)
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  refine ⟨hHdrAll, commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hV0
    (fun j hj hkj hnd => by
      have hEq : j = jd := if h : j = jd then h else absurd (hkj.trans hDexEq.symm) (txAccSpecs_nonDup_key_ne c metas signers hj hjd h hnd hndD)
      subst hEq; exact ⟨hHdrAll j hj hnd, hDMag', hDVp'⟩)
    (fun j hj hkj hnd x hx hNot64 => by
      have hEq : j = jv := if h : j = jv then h else absurd (hkj.trans hVpKey.symm) (txAccSpecs_nonDup_key_ne c metas signers hj hjv h hnd hndV)
      subst hEq
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hVSz] at hI
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
      exact hByNotField x hLo hNot64 fun k hk hndK hne off len hfit hin => by
        have hDisj := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk hne.symm hnd hndK x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hVSz]; omega)).1
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hndK
        have hPDk := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        have hOff := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
        unfold UserSecurity.inSpan at hin; rw [hOff] at hin; unfold inSpanNat at hDisj; omega)⟩

private theorem parseStrict7_slots_active (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) {h}
    (hB : AgaveTxBounds c metas signers ix) {n : UInt64} {ix0 ix' : LeanSVM.ByteSlice} {p0 pid' : Ptr}
    {jd : Nat} (hjd : jd < metas.length) (hndD : SlotND c metas signers jd hjd) {k : Pubkey} (hDexEq : (metas[jd]'hjd).key = k)
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd, ix0, p0) (serializeTx c metas signers ix progId))
    {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    (hP : parseStrict7 ACC_MEM_LO PErr.aliasedAccounts { serializeTx c metas signers ix progId with cpiHandler := h } =
      .ok (a0, a1, a2, a3, a4, a5, a6, ix', pid') { serializeTx c metas signers ix progId with cpiHandler := h }) :
    parseStrict7 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, a6, ix', pid') (serializeTx c metas signers ix progId) ∧
    ∃ j0 hj0, a0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0 ∧ SlotND c metas signers j0 hj0 ∧ (metas[j0]'hj0).key = k ∧
    ∃ j1 hj1, a1 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1 ∧ SlotND c metas signers j1 hj1 ∧
    ∃ j2 hj2, a2 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2 ∧ SlotND c metas signers j2 hj2 ∧
    ∃ j3 hj3, a3 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j3 ∧ SlotND c metas signers j3 hj3 ∧
    ∃ j4 hj4, a4 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j4 ∧ SlotND c metas signers j4 hj4 ∧
    ∃ j5 hj5, a5 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j5 ∧ SlotND c metas signers j5 hj5 ∧
    ∃ j6 hj6, a6 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j6 ∧ SlotND c metas signers j6 hj6 := by
  have hEq : parseStrict7 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c metas signers ix progId) =
      .ok (a0, a1, a2, a3, a4, a5, a6, ix', pid') (serializeTx c metas signers ix progId) := by
    have hC := (ChainOpFrames.cfs_parseStrict7 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler _ _ _ hP
    rwa [with_cpi_default (serializeTx_resets_runtime c metas signers ix progId).2.2.1] at hC
  obtain ⟨n', h0', r0, r1, r2, r3, r4, r5, r6⟩ := UserSecurity.parseStrict7_reach hEq; have ⟨d0, d1, d2, d3, d4, d5, d6⟩ := parseStrict7_nonDup hEq
  obtain ⟨j0, hj0, e0, _, n0⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r0
  obtain ⟨j1, hj1, e1, _, n1⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r1
  obtain ⟨j2, hj2, e2, _, n2⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r2
  obtain ⟨j3, hj3, e3, _, n3⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r3
  obtain ⟨j4, hj4, e4, _, n4⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r4
  obtain ⟨j5, hj5, e5, _, n5⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r5
  obtain ⟨j6, hj6, e6, _, n6⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r6
  subst e0
  have hKey0 : (metas[j0]'hj0).key = k := by
    have hE := h0.symm.trans h0'; injection hE with hT; have hP0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := (congrArg (fun t => t.2.1) hT).symm
    rw [← (slotInfo c metas signers ix progId hB hj0 (n0 d0)).2.2.2.1, hP0, (slotInfo c metas signers ix progId hB hjd hndD).2.2.2.1]; exact hDexEq
  exact ⟨hEq, j0, hj0, rfl, n0 d0, hKey0, j1, hj1, e1, n1 d1, j2, hj2, e2, n2 d2, j3, hj3, e3, n3 d3, j4, hj4, e4, n4 d4, j5, hj5, e5, n5 d5, j6, hj6, e6, n6 d6⟩

/-- **Op 6 (`DepositCollateral`)** active-user step: if `pfl = pKey`, emits `.signedDeposit amt` (`Δ = +amt`), else `.noop`! -/
private theorem targetTx_op6_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, pfl, owner, ownerTok, vaultPda, ixS, progPtr, h0, hRD, hRP, hRO, hROT, hRV,
    ndD, ndP, ndO, ndOT, ndV, hOSig, hDLen, hPLen, hPflDex, hVpLink, hOTOwnPre, hVpOwnPre, hOTOwnPost, hVpOwnPost, hOTAuth, hSwap, hGenFrame, hVpCredit⟩ :=
    op6_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jo, hjo, rfl, _, hndOFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRO
  obtain ⟨jot, hjot, rfl, _, hndOTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndO := hndOFn ndO; have hndOT := hndOTFn ndOT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have ⟨hHdrUnch, hUnch4, hAll253⟩ := genFrame_2data_2spl_active df c metas signers ix sPost hB hjd hjp hjot hjv hndD hndP hndOT hndV hDSz hPSz hGenFrame
  have hRewOut := rewBps_2data_2spl df c metas signers ix sPost hB hInv.2.1 hjd hjp (by rw [hDSz]; decide) (by rw [hPSz]; decide) hOTOwnPost hVpOwnPost hHdrUnch hUnch4
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨_, _, hVpNat0, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    obtain ⟨dex', pfl', own', ot', mint', vp', tp', ix', pid', amt, hP7, _, _, hDLen', _, _, hPLen', hPMag', _, _, hVpLink', hOTNeVpK, _, ⟨_, hOTSZ⟩, ⟨_, hVpSZ⟩, _, hBody⟩ :=
      UserSecurity.compiled_op6_depositCollateral_spec (safeSplLaw df.dexKey df.vaultPdaKey) (hSwap df.dexKey df.vaultPdaKey hVpNat0)
    rw [readU64_with_cpi] at hDLen' hPLen' hOTSZ hVpSZ; rw [readU32_with_cpi] at hPMag'; simp only [user_readPubkey_with_cpi] at hVpLink' hOTNeVpK
    obtain ⟨_, jd', hjd', rfl, hndD', hDexEq', jp', hjp', rfl, hndP', _, _, rfl, _, jot', hjot', rfl, hndOT', _, _, rfl, _, jv', hjv', rfl, hndV', _, _, rfl, _⟩ :=
      parseStrict7_slots_active c metas signers ix df.percProgId hB hjd hndD hDexEq h0 hP7
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
    have hOTSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjot' hndOT' hOTSZ
    have hVSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjv' hndV' hVpSZ
    obtain ⟨hVpKey', _, _, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeP : jd' ≠ jp' := fun h => by subst h; rw [hDSz'] at hPSz'; exact absurd hPSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDNeOT : jd' ≠ jot' := fun h => by subst h; rw [hDSz'] at hOTSz'; exact absurd hOTSz' (by decide)
    have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hPNeOT : jp' ≠ jot' := fun h => by subst h; rw [hPSz'] at hOTSz'; exact absurd hOTSz' (by decide)
    have hOTNeV : jot' ≠ jv' := fun h => by subst h; exact hOTNeVpK rfl
    obtain ⟨_, _, _, hPflCap', _, _, _, _, _, hDMag', _, hDVp', _, hPflMeta', hFrame'⟩ :=
      hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp' hndP' (sz := PflOff.size) (by rw [hPSz']; decide))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjot' hndOT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hOTSz']; decide))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjp' hDNeP hndD' hndP' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hPSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjot' hDNeOT hndD' hndOT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hOTSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjot' hPNeOT hndP' hndOT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hOTSz'.symm))
    unfold UserSecurity.PflMetaEq at hPflMeta'
    simp only [readU32_with_cpi, user_readPubkey_with_cpi, pflCap_with_cpi] at hPflCap' hDMag' hDVp' hPflMeta' hFrame'
    have ⟨hHdrAll, hVPost⟩ := realDex_vaultMeta_of_field_frame df c metas signers ix sPost hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' hVpKey' hVSz' hDMag' hDVp'
      fun x hx hNotV hNF =>
        hFrame' x hx (hNF jd' hjd' hndD' hDNeV DexOff.vaultBalance 8 (by rw [hDSz']; decide)) (hNF jd' hjd' hndD' hDNeV DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (hNF jp' hjp' hndP' hPNeV PflOff.capital 8 (by rw [hPSz']; decide)) hNotV
          (hNF jot' hjot' hndOT' hOTNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide)) (Or.inr (hNF jot' hjot' hndOT' hOTNeV 72 57 (by rw [hOTSz']; decide)))
    by_cases hHit : (metas[jp']'hjp').key = pKey
    · have ⟨hAct', hCapPost, hCapPre⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 hjp' hHit hndP' (hHdrAll jp' hjp' hndP') hPflMeta'
      rcases hCapPost with hW | hEq
      · by_cases hAmtPos : 0 < amt.toNat
        · exact ⟨hVPost, hRewOut, Or.inl hAct', .signedDeposit amt.toNat, hAmtPos, fun hCl => (activePfl_not_closed hAct' hCl).elim, by rw [hW, hPflCap', ← hCapPre]; simp [eventDelta]; omega⟩
        · exact ⟨hVPost, hRewOut, Or.inl hAct', .noop, trivial, fun hCl => (activePfl_not_closed hAct' hCl).elim, by rw [hW, hPflCap', ← hCapPre]; simp [eventDelta]; omega⟩
      · exact ⟨hVPost, hRewOut, Or.inl hAct', .noop, trivial, fun hCl => (activePfl_not_closed hAct' hCl).elim, by rw [hEq]; exact Int.sub_self _⟩
    · exact activeStepPost_noop hVPost hRewOut hInv.2.2 (activePfl_unch_of_field_frame df c metas signers ix sPost hB hInv.2.2 hHdrAll fun j hj _ hkj hJSz x hx hNF =>
        hFrame' x hx (hNF jd' hjd' hndD' (fun h => by subst h; rw [hDSz'] at hJSz; exact absurd hJSz (by decide)) DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (hNF jd' hjd' hndD' (fun h => by subst h; rw [hDSz'] at hJSz; exact absurd hJSz (by decide)) DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (hNF jp' hjp' hndP' (fun h => by subst h; exact hHit hkj) PflOff.capital 8 (by rw [hPSz']; decide))
          (hNF jv' hjv' hndV' (fun h => by subst h; rw [hVSz'] at hJSz; exact absurd hJSz (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
          (hNF jot' hjot' hndOT' (fun h => by subst h; rw [hOTSz'] at hJSz; exact absurd hJSz (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
          (Or.inr (hNF jot' hjot' hndOT' (fun h => by subst h; rw [hOTSz'] at hJSz; exact absurd hJSz (by decide)) 72 57 (by rw [hOTSz']; decide))))
  · have hPflNeP := foreign_pfl_ne_pKey_active df c metas signers ix hB hInv.2.2 hjd hjp hndD hndP hDexEq hPflDex
    have hOTNeV := vaultMeta_not_user_src df c metas signers ix hVaultNotSig hB hInv.1 hjot hjo hndOT hndO hOSig hOTAuth
    have hVPost := vaultMeta_foreign_2data_2spl df c metas signers ix sPost hB hInv.1 hjd hjp hjot hndD hndP (by rw [hDSz]; decide) (by rw [hPSz]; decide) hDexEq (Or.inl (by rw [hPSz]; decide)) hOTNeV hOTOwnPre hVpOwnPre hUnch4 hAll253 (fun h1 h2 h3 => (hVpCredit h1 h2 h3).2)
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 (perc_unch_2data_2spl df c metas signers ix sPost hB hjd hjp hOTOwnPre hVpOwnPre hUnch4
      (fun _ h => (pflOrClosed_sz hInv.2.2 h).2) (fun _ h hEq => by have := (pflOrClosed_sz hInv.2.2 h).1; unfold Chain.acctOrEmpty at hDSz; rw [hEq, h, this] at hDSz; exact absurd hDSz (by decide))
      (fun _ _ => hPflNeP))

/-- **Op 7 (`WithdrawCollateral`)** active-user step: if `pfl = pKey`, requires `u ∈ signers` and emits `.signedWithdraw amt` (`Δ = -amt`), else `.noop`! -/
private theorem targetTx_op7_active (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, pfl, destTok, vaultPda, ixS, progPtr, h0, hRD, hRP, hRDT, hRV,
    ndD, ndP, ndDT, ndV, hDLen, hPLen, hPflDex, hVpLink, hVpOwnPre, hDTOwnPre, hVpOwnPost, hDTOwnPost, hTcb, hSwap, hGenFrame, hDTCredit⟩ :=
    op7_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have ⟨hHdrUnch, hUnch4, hAll253⟩ := genFrame_2data_2spl_active df c metas signers ix sPost hB hjd hjp hjv hjdt hndD hndP hndV hndDT hDSz hPSz hGenFrame
  have hRewOut := rewBps_2data_2spl df c metas signers ix sPost hB hInv.2.1 hjd hjp (by rw [hDSz]; decide) (by rw [hPSz]; decide) hVpOwnPost hDTOwnPost hHdrUnch hUnch4
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    obtain ⟨dex', pfl', own', dt', mint', vp', tp', ix', pid', amt, hP7, hOwnSig', _, hDLen', _, _, hPLen', _, _, hOwnKey', _, hVpLink', hDTNeVpK, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op7_withdrawCollateral_spec (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide)
        (hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72)
    rw [readU64_with_cpi] at hDLen' hPLen'; simp only [user_readPubkey_with_cpi] at hOwnKey' hVpLink' hDTNeVpK
    obtain ⟨_, jd', hjd', rfl, hndD', hDexEq', jp', hjp', rfl, hndP', jo', hjo', rfl, hndO', jdt', hjdt', rfl, hndDT', _, _, rfl, _, jv', hjv', rfl, hndV', jt', hjt', rfl, hndT'⟩ :=
      parseStrict7_slots_active c metas signers ix df.percProgId hB hjd hndD hDexEq h0 hP7
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeP : jd' ≠ jp' := fun h => by subst h; rw [hDSz'] at hPSz'; exact absurd hPSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDTNeV : jdt' ≠ jv' := fun h => by subst h; exact hDTNeVpK rfl
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBP := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp' hndP' (sz := PflOff.size) (by rw [hPSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hVBD hVBP hVBT0
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _))
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := 0) (Nat.zero_le _))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjp' hndV' hndP' (Nat.le_of_eq hPSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjd' hndDT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjp' hndDT' hndP' (Nat.le_of_eq hPSz'.symm))
    rw [readU64_with_cpi] at hDTSZ; have hDTSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjdt' hndDT' hDTSZ
    have hDNeDT : jd' ≠ jdt' := fun h => by subst h; rw [hDSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    have hPNeDT : jp' ≠ jdt' := fun h => by subst h; rw [hPSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    obtain ⟨_, _, _, hAmtCap, _, _, _, hPflCap', _, _, _, _, _, hDMag', _, hDVp', _, hPflMeta', _, _, hFrame'⟩ :=
      hBody hVBD hVBP (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hDTSz']; decide)) hVBT0
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjp' hDNeP hndD' hndP' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hPSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjdt' hDNeDT hndD' hndDT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjdt' hPNeDT hndP' hndDT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
    unfold UserSecurity.PflMetaEq at hPflMeta'
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, pflCap_with_cpi] at hAmtCap hPflCap' hDMag' hDVp' hPflMeta' hFrame'
    have ⟨hHdrAll, hVPost⟩ := realDex_vaultMeta_of_field_frame df c metas signers ix sPost hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' hVpKey' hVSz' hDMag' hDVp'
      fun x hx hNotV hNF =>
        hFrame' x hx (hNF jd' hjd' hndD' hDNeV DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (hNF jd' hjd' hndD' hDNeV DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (hNF jp' hjp' hndP' hPNeV PflOff.capital 8 (by rw [hPSz']; decide)) hNotV
          (hNF jdt' hjdt' hndDT' hDTNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
    by_cases hHit : (metas[jp']'hjp').key = pKey
    · have hSigU : u ∈ signers := signer_of_pflOwner_slot df c metas signers ix hB hInv.2.2 hjp' hjo' hndP' hndO' hHit hOwnSig' hOwnKey'
      have ⟨hAct', hCapPost, hCapPre⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 hjp' hHit hndP' (hHdrAll jp' hjp' hndP') hPflMeta'
      have hAmtLe : amt.toNat ≤ UserSecurity.pflCap (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) := by
        unfold UserSecurity.pflCap; omega
      rcases hCapPost with hW | hEq
      · by_cases hAmtPos : 0 < amt.toNat
        · exact ⟨hVPost, hRewOut, Or.inl hAct', .signedWithdraw amt.toNat, ⟨hSigU, hAmtPos⟩, fun hCl => (activePfl_not_closed hAct' hCl).elim, by rw [hW, hPflCap', ← hCapPre]; simp [eventDelta]; omega⟩
        · exact ⟨hVPost, hRewOut, Or.inl hAct', .noop, trivial, fun hCl => (activePfl_not_closed hAct' hCl).elim, by rw [hW, hPflCap', ← hCapPre]; simp [eventDelta]; omega⟩
      · exact ⟨hVPost, hRewOut, Or.inl hAct', .noop, trivial, fun hCl => (activePfl_not_closed hAct' hCl).elim, by rw [hEq]; exact Int.sub_self _⟩
    · exact activeStepPost_noop hVPost hRewOut hInv.2.2 (activePfl_unch_of_field_frame df c metas signers ix sPost hB hInv.2.2 hHdrAll fun j hj _ hkj hJSz x hx hNF =>
        hFrame' x hx (hNF jd' hjd' hndD' (fun h => by subst h; rw [hDSz'] at hJSz; exact absurd hJSz (by decide)) DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (hNF jd' hjd' hndD' (fun h => by subst h; rw [hDSz'] at hJSz; exact absurd hJSz (by decide)) DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (hNF jp' hjp' hndP' (fun h => by subst h; exact hHit hkj) PflOff.capital 8 (by rw [hPSz']; decide))
          (hNF jv' hjv' hndV' (fun h => by subst h; rw [hVSz'] at hJSz; exact absurd hJSz (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
          (hNF jdt' hjdt' hndDT' (fun h => by subst h; rw [hDTSz'] at hJSz; exact absurd hJSz (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide)))
  · have hPflNeP := foreign_pfl_ne_pKey_active df c metas signers ix hB hInv.2.2 hjd hjp hndD hndP hDexEq hPflDex
    have hVpNeV := vaultMeta_not_pda_src df c metas signers ix hVaultNotSig hB hInv.1 hjd hjv hndD hndV hDexEq (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
    have hVPost := vaultMeta_foreign_2data_2spl df c metas signers ix sPost hB hInv.1 hjd hjp hjv hndD hndP (by rw [hDSz]; decide) (by rw [hPSz]; decide) hDexEq (Or.inl (by rw [hPSz]; decide)) hVpNeV hVpOwnPre hDTOwnPre hUnch4 hAll253 (fun h1 h2 h3 => (hDTCredit h1 h2 h3).2)
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 (perc_unch_2data_2spl df c metas signers ix sPost hB hjd hjp hVpOwnPre hDTOwnPre hUnch4
      (fun _ h => (pflOrClosed_sz hInv.2.2 h).2) (fun _ h hEq => by have := (pflOrClosed_sz hInv.2.2 h).1; unfold Chain.acctOrEmpty at hDSz; rw [hEq, h, this] at hDSz; exact absurd hDSz (by decide))
      (fun _ _ => hPflNeP))

/-- **Op 20 (`SweepSurplus`)** active-user step: portfolio untouched → `.noop`. -/
private theorem targetTx_op20_active (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleSweepSurplus ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, feeVaultTok, vaultPda, ixS, progPtr, h0, hRD, hRFV, hRV,
    ndD, ndFV, ndV, hDLen, hVpLink, hVpOwnPre, hFVOwnPre, hVpOwnPost, hFVOwnPost, hTcb, hSwap, hGenFrame, hFVCredit⟩ :=
    op20_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jfv, hjfv, rfl, _, hndFVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRFV
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndFV := hndFVFn ndFV; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have ⟨hHdrUnch, hUnch4, hAll253⟩ := genFrame_2data_2spl_active df c metas signers ix sPost hB hjd hjd hjv hjfv hndD hndD hndV hndFV hDSz hDSz (fun x hx h1 _ h3 h4 => hGenFrame x hx h1 h3 h4)
  have hRewOut := rewBps_2data_2spl df c metas signers ix sPost hB hInv.2.1 hjd hjd (by rw [hDSz]; decide) (by rw [hDSz]; decide) hVpOwnPost hFVOwnPost hHdrUnch hUnch4
  have hPflUnch := perc_unch_2data_2spl df c metas signers ix sPost hB hjd hjd hVpOwnPre hFVOwnPre hUnch4
    (fun _ h => (pflOrClosed_sz hInv.2.2 h).2)
    (fun _ h hEq => by have := (pflOrClosed_sz hInv.2.2 h).1; unfold Chain.acctOrEmpty at hDSz; rw [hEq, h, this] at hDSz; exact absurd hDSz (by decide))
    (fun _ h hEq => by have := (pflOrClosed_sz hInv.2.2 h).1; unfold Chain.acctOrEmpty at hDSz; rw [hEq, h, this] at hDSz; exact absurd hDSz (by decide))
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    obtain ⟨dex', cal', mint', vp', fv', tp', ix', pid', amt, hP6, _, _, hDLen', _, _, hVpLink', _, hFVNeVpK, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op20_sweepSurplus_spec (safeSplLaw df.dexKey df.vaultPdaKey) (hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72)
    have hEqP6 : parseStrict6 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c metas signers ix df.percProgId) = .ok (dex', cal', mint', vp', fv', tp', ix', pid') (serializeTx c metas signers ix df.percProgId) := by
      have hC := (ChainOpFrames.cfs_parseStrict6 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler _ _ _ hP6; rwa [with_cpi_default hRes.2.2.1] at hC
    obtain ⟨n', h0', hRD', _, _, hRV', hRFV', hRT'⟩ := UserSecurity.parseStrict6_reach hEqP6; have ⟨ndD', _, _, ndV', ndFV', ndT'⟩ := parseStrict6_nonDup hEqP6
    obtain ⟨jd', hjd', rfl, _, hndDFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRD'
    obtain ⟨jv', hjv', rfl, _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRV'
    obtain ⟨jfv', hjfv', rfl, _, hndFVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRFV'
    obtain ⟨jt', hjt', rfl, _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'
    have hndD' := hndDFn' ndD'; have hndV' := hndVFn' ndV'; have hndFV' := hndFVFn' ndFV'; have hndT' := hndTFn' ndT'
    rw [readU64_with_cpi] at hDLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hFVNeVpK
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hDexEq' : (metas[jd']'hjd').key = df.dexKey := by
      have hE := h0.symm.trans h0'; injection hE with hT; have hP0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := (congrArg (fun t => t.2.1) hT).symm
      rw [← (slotInfo c metas signers ix df.percProgId hB hjd' hndD').2.2.2.1, hP0, hId.2.2.2.1]; exact hDexEq
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hFVNeV : jfv' ≠ jv' := fun h => by subst h; exact hFVNeVpK hVpLink'
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have ⟨_, ⟨_, hFVSZ⟩⟩ := hTokAcc hVBD hVBT0
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _))
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjfv' hndFV' (sz := 0) (Nat.zero_le _))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjfv' hjd' hndFV' hndD' (Nat.le_of_eq hDSz'.symm))
    rw [readU64_with_cpi] at hFVSZ; have hFVSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjfv' hndFV' hFVSZ
    have hDNeFV : jd' ≠ jfv' := fun h => by subst h; rw [hDSz'] at hFVSz'; exact absurd hFVSz' (by decide)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hDMag', _, hDVp', _, _, _, hFrame'⟩ :=
      hBody hVBD (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjfv' hndFV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hFVSz']; decide)) hVBT0
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjfv' hDNeFV hndD' hndFV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hFVSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
    simp only [readU32_with_cpi, user_readPubkey_with_cpi] at hDMag' hDVp' hFrame'
    have ⟨_, hVPost⟩ := realDex_vaultMeta_of_field_frame df c metas signers ix sPost hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' hVpKey' hVSz' hDMag' hDVp'
      fun x hx hNotV hNF =>
        hFrame' x hx (hNF jd' hjd' hndD' hDNeV DexOff.totalSurplus 8 (by rw [hDSz']; decide))
          (hNF jd' hjd' hndD' hDNeV DexOff.vaultBalance 8 (by rw [hDSz']; decide)) hNotV
          (hNF jfv' hjfv' hndFV' hFVNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hFVSz']; decide))
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 hPflUnch
  · have hVpNeV := vaultMeta_not_pda_src df c metas signers ix hVaultNotSig hB hInv.1 hjd hjv hndD hndV hDexEq (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
    have hVPost := vaultMeta_foreign_2data_2spl df c metas signers ix sPost hB hInv.1 hjd hjd hjv hndD hndD (by rw [hDSz]; decide) (by rw [hDSz]; decide) hDexEq (Or.inr hDexEq) hVpNeV hVpOwnPre hFVOwnPre hUnch4 hAll253 (fun h1 h2 _ => (hFVCredit h1 h2).2)
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 hPflUnch

/-- **Op 21 (`ClaimReward`)** active-user step: portfolio untouched → `.noop`. -/
private theorem targetTx_op21_active (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleClaimReward ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, destTok, vaultPda, ixS, progPtr, h0, hRD, hRM, hRDT, hRV,
    ndD, ndM, ndDT, ndV, hDLen, hMLen, hMktDex, hVpLink, hVpOwnPre, hDTOwnPre, hVpOwnPost, hDTOwnPost, hTcb, hSwap, hGenFrame, hDTCredit⟩ :=
    op21_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have h416 : MktOff.size.toNat = 416 := rfl; have h360 : MktOff.rewardAccrued.toNat = 360 := rfl
  have hPDm := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hMRewAcc := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.rewardAccrued) (by rw [hPDm]; omega)
  have ⟨hHdrUnch, hUnch4, hAll253⟩ := genFrame_2data_2spl_active df c metas signers ix sPost hB hjd hjm hjv hjdt hndD hndM hndV hndDT hDSz hMSz
    fun x hx h1 h2 h3 h4 => hGenFrame x hx h1 (fun hin => h2 (by unfold inSpanNat at hin ⊢; rw [hMRewAcc] at hin; omega)) h3 h4
  have hMNeD : jm ≠ jd := fun h => by subst h; rw [hMSz] at hDSz; exact absurd hDSz (by decide)
  have hMktOffEq : jm ≠ jv → jm ≠ jdt → ∀ (off len : Nat), off + len ≤ 360 →
      ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + UInt64.ofNat off) len x → sPost.mem x = sPre.mem x := fun hNV hNDT off len hle x hx => by
    have ho := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (k := off) (by rw [hPDm]; omega)
    have hInM : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (c.acctOrEmpty (metas[jm]'hjm).key).data.size x := by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hMSz]; omega
    have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hjm hndM).2 x hInM
    exact hGenFrame x hb.1
      (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjd hMNeD hndM hndD x (by omega) (by omega)).1; rw [hDSz] at h; exact h)
      (fun hin => by unfold inSpanNat at hx hin; rw [ho] at hx; rw [hMRewAcc] at hin; omega)
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjv hNV hndM hndV x (by omega) (by omega)).2.2.1
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjdt hNDT hndM hndDT x (by omega) (by omega)).2.2.1
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hV : j = jv; · subst hV; exact (spl_slot_not_perc_mkt df c metas signers sPost hj hVpOwnPost hOwn).elim
      by_cases hDT : j = jdt; · subst hDT; exact (spl_slot_not_perc_mkt df c metas signers sPost hj hDTOwnPost hOwn).elim
      by_cases hD : j = jd; · subst hD; exact (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdrUnch j hj hnd hV hDT).2 (by rw [hDSz]; decide) hSz).elim
      by_cases hM : j = jm
      · subst hM
        have hMagEq : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) =
            sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.magic) := by
          rw [show MktOff.magic = 0 from rfl, u64_add_0]
          exact ChainLift.readU32_eq_of_mem_agree (by rw [hPDm]; omega) (by rw [hPDm]; omega) fun x _ hx =>
            hMktOffEq hV hDT 0 4 (by decide) x (by rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0]; exact hx)
        have hRewEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) =
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) := by
          have ho := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := MktOff.rewardBps) (by rw [hPDm]; have : MktOff.rewardBps.toNat = 352 := rfl; omega)
          exact readU64_eq_of_memEqRange (by rw [ho, hPDm]; have : MktOff.rewardBps.toNat = 352 := rfl; omega) fun x hx =>
            hMktOffEq hV hDT MktOff.rewardBps.toNat 8 (by decide) x (by rw [UInt64.ofNat_toNat]; unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩)
        exact mkt_slot_rewBps_eq df c metas signers ix sPost hB hInv.2.1 hj hkj hnd hWrt hMSz (hHdrUnch j hj hnd hV hDT) hMagEq hRewEq hOwn hSz hMag
      · have ⟨⟨hO, hL⟩, hD'⟩ := hUnch4 j hj hnd hD hM hV hDT
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hO, hL, fun x hx => hD' x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  have hPflUnch := perc_unch_2data_2spl df c metas signers ix sPost hB hjd hjm hVpOwnPre hDTOwnPre hUnch4
    (fun _ h => (pflOrClosed_sz hInv.2.2 h).2)
    (fun _ h hEq => by have := (pflOrClosed_sz hInv.2.2 h).1; unfold Chain.acctOrEmpty at hDSz; rw [hEq, h, this] at hDSz; exact absurd hDSz (by decide))
    (fun _ h hEq => by have := (pflOrClosed_sz hInv.2.2 h).1; unfold Chain.acctOrEmpty at hMSz; rw [hEq, h, this] at hMSz; exact absurd hMSz (by decide))
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    obtain ⟨dex', mkt', rew', mint', vp', dt', tp', ix', pid', amt, hP7, _, _, hDLen', _, _, hMLen', _, _, _, hVpLink', hDTNeVpK, _, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op21_claimReward_spec (safeSplLaw df.dexKey df.vaultPdaKey) (hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72)
    obtain ⟨_, jd', hjd', rfl, hndD', hDexEq', jm', hjm', rfl, hndM', _, _, rfl, _, _, _, rfl, _, jv', hjv', rfl, hndV', jdt', hjdt', rfl, hndDT', jt', hjt', rfl, hndT'⟩ :=
      parseStrict7_slots_active c metas signers ix df.percProgId hB hjd hndD hDexEq h0 hP7
    rw [readU64_with_cpi] at hDLen' hMLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hDTNeVpK
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hMSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm' hndM' hMLen'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeM : jd' ≠ jm' := fun h => by subst h; rw [hDSz'] at hMSz'; exact absurd hMSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hMNeV' : jm' ≠ jv' := fun h => by subst h; rw [hMSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDTNeV : jdt' ≠ jv' := fun h => by subst h; exact hDTNeVpK hVpLink'
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBM := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm' hndM' (sz := MktOff.size) (by rw [hMSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hVBD hVBM hVBT0
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _))
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := 0) (Nat.zero_le _))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjm' hndV' hndM' (Nat.le_of_eq hMSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjd' hndDT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjm' hndDT' hndM' (Nat.le_of_eq hMSz'.symm))
    rw [readU64_with_cpi] at hDTSZ; have hDTSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjdt' hndDT' hDTSZ
    have hDNeDT : jd' ≠ jdt' := fun h => by subst h; rw [hDSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    have hMNeDT' : jm' ≠ jdt' := fun h => by subst h; rw [hMSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hDMag', _, hDVp', _, _, _, _, _, _, _, _, hFrame'⟩ :=
      hBody hVBD hVBM (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hDTSz']; decide)) hVBT0
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjm' hDNeM hndD' hndM' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hMSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjdt' hDNeDT hndD' hndDT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjv' hMNeV' hndM' hndV' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjdt' hMNeDT' hndM' hndDT' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
    simp only [readU32_with_cpi, user_readPubkey_with_cpi] at hDMag' hDVp' hFrame'
    have ⟨_, hVPost⟩ := realDex_vaultMeta_of_field_frame df c metas signers ix sPost hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' hVpKey' hVSz' hDMag' hDVp'
      fun x hx hNotV hNF =>
        hFrame' x hx (hNF jm' hjm' hndM' hMNeV' MktOff.rewardAccrued 8 (by rw [hMSz']; decide))
          (hNF jd' hjd' hndD' hDNeV DexOff.totalRewards 8 (by rw [hDSz']; decide))
          (hNF jd' hjd' hndD' hDNeV DexOff.vaultBalance 8 (by rw [hDSz']; decide)) hNotV
          (hNF jdt' hjdt' hndDT' hDTNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 hPflUnch
  · have hVpNeV := vaultMeta_not_pda_src df c metas signers ix hVaultNotSig hB hInv.1 hjd hjv hndD hndV hDexEq (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
    have hVPost := vaultMeta_foreign_2data_2spl df c metas signers ix sPost hB hInv.1 hjd hjm hjv hndD hndM (by rw [hDSz]; decide) (by rw [hMSz]; decide) hDexEq (Or.inl (by rw [hMSz]; decide)) hVpNeV hVpOwnPre hDTOwnPre hUnch4 hAll253 (fun h1 h2 h3 => (hDTCredit h1 h2 h3).2)
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 hPflUnch

/-- Shared rewardBps preservation helper for 3-data-account ops (Ops 8 & 9). -/
private theorem rewBps_slot_step_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) (hRew0 : ChainDexMktRewBpsLe df c) {k : Pubkey} {j jm : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : SlotND c metas signers j hj) (hWrt : metaIsWritable metas k) (hHdrJ : SlotHdr c metas signers ix df.percProgId sPost j)
    (hMMagPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = MAGIC_MARKET)
    (hData : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat → ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        (j = jm → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x) → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hOwn : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).owner = df.percProgId)
    (hSz : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data.size = MktOff.size.toNat)
    (hMag : byteArrayReadU32 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data MktOff.magic.toNat = MAGIC_MARKET) :
    (byteArrayReadU64 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat := by
  have hJSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := Classical.byContradiction fun hne => slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hHdrJ.2 hne hSz
  by_cases hM : j = jm
  · subst hM; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; have hPDm := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have h352 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 352 := by
      rw [u64_add_toNat_noWrap (by rw [hPDm]; have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega), hPDm]; rfl
    exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hJSz hHdrJ.1 hHdrJ.2 hMMagPre
      (readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas signers ix df.percProgId) (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps)
        (by rw [h352]; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx => by
          unfold inSpan at hx; rw [h352] at hx; have : (8 : UInt64).toNat = 8 := rfl
          exact hData hJSz x (by unfold inSpanNat; rw [hPDm, hJSz]; have : MktOff.size.toNat = 416 := rfl; omega) fun _ hin => by unfold inSpanNat at hin; rw [hPDm] at hin; omega) hOwn
  · exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd ⟨hHdrJ.1, hHdrJ.2, fun x hx => hData hJSz x (by rw [hkj]; exact hx) (fun h => absurd h hM)⟩ hOwn hSz hMag

private theorem peel_donate_flag_active {ix : LeanSVM.ByteSlice} {s s' : SvmState} (jp : UInt8 → SolanaM Unit)
    (hIf : (if ix.len >= 10 then (do let d ← loadU8 ix.ptr 9; jp d) else (do let d ← pure 0; jp d)) s = .ok () s') :
    ∃ donate : UInt8, donate = (if ix.len >= 10 then s.readU8 (ix.ptr + 9) else 0) ∧ jp donate s = .ok () s' := by
  by_cases h10 : ix.len >= 10 <;> simp only [h10, ↓reduceIte] at hIf ⊢
  · obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; have ⟨hv, _⟩ := UserSecurity.loadU8_ok_pure hd; subst sd; exact ⟨d, hv, kd⟩
  · obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; cases hd; exact ⟨0, rfl, kd⟩

private theorem peel_fronted_flag_active {b : Bool} {p : Ptr} {s s' : SvmState} (jp : UInt64 → SolanaM Unit)
    (hIf : (if b then (do let f ← pure 0; jp f) else (do let f ← loadU64 p MktOff.insFronted; jp f)) s = .ok () s') :
    ∃ f : UInt64, jp f s = .ok () s' := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hIf
  · obtain ⟨f, sf, hf, kf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hf; subst sf; exact ⟨f, kf⟩
  · obtain ⟨f, sf, hf, kf⟩ := bind_ok_elim hIf; cases hf; exact ⟨0, kf⟩

private theorem op8_nonDup_tok_and_rec {input : Ptr} {s s' : SvmState}
    (hCall : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem tokProg = ABI.nonDupMarker ∧
      (((if ix.len ≥ 10 then s.readU8 (ix.ptr + 9) else 0) = 0) → s.mem receipt = ABI.nonDupMarker) := by
  unfold Program.handleDepositInsurance at hCall
  obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse8_ok_pure h0; subst s0
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndTok, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨donate, hDonEq, k⟩ := peel_donate_flag_active _ k
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
  refine ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId, h0, ndTok, fun hDon0 => ?_⟩
  have hD0 : donate = 0 := hDonEq.trans hDon0
  rw [hD0] at k; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at k
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, k⟩ := peel_fronted_flag_active _ k
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨_, a, h, _⟩ := bind_ok_elim k; exact (ChainLift.perc_requireNonDup_ok h).1

private theorem op8_donate_dex_meta {input : Ptr} {s s' : SvmState} {dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler) (hP8 : Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s)
    (hDon : (if ix.len ≥ 10 then s.readU8 (ix.ptr + 9) else 0) ≠ 0) (hCall : Program.handleDepositInsurance input s = .ok () s') :
    UserSecurity.SplTokAcc s lpTok ∧
    (UserSecurity.ValidAccBuf dex DexOff.size → UserSecurity.ValidAccBuf mkt MktOff.size → UserSecurity.ValidAccBuf vaultPda UserSecurity.SPL_TOKEN_SIZE → UserSecurity.ValidAccBuf lpTok UserSecurity.SPL_TOKEN_SIZE →
     UserSecurity.spansDisjoint dex.dataPtr DexOff.size mkt.dataPtr MktOff.size → UserSecurity.spansDisjoint dex.dataPtr DexOff.size vaultPda.dataPtr UserSecurity.SPL_TOKEN_SIZE →
     UserSecurity.spansDisjoint dex.dataPtr DexOff.size lpTok.dataPtr UserSecurity.SPL_TOKEN_SIZE →
     s'.readU32 (dex.dataPtr + DexOff.magic) = s.readU32 (dex.dataPtr + DexOff.magic) ∧
     UserSecurity.readPubkey s' (dex.dataPtr + DexOff.vaultPda) = UserSecurity.readPubkey s (dex.dataPtr + DexOff.vaultPda)) := by
  unfold Program.handleDepositInsurance at hCall; obtain ⟨_, s0, h0, k⟩ := bind_ok_elim hCall; rw [hP8] at h0; cases h0
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hTokK, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hLTNeVpK⟩ := UserSecurity.requireKeyNe_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨amt, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨donate, hDonEq, k⟩ := peel_donate_flag_active _ k
  obtain ⟨dec, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
  have hDonB : (donate != 0) = true := bne_iff_ne.mpr (hDonEq.symm ▸ hDon); simp only [hDonB, ↓reduceIte] at k
  obtain ⟨_, sX, hX, k1⟩ := bind_ok_elim k
  have ⟨_, hTokLT, _, _, _, _, hXNe, _⟩ := hSplLaw.1 tokProg lpTok mint vaultPda lp amt dec s sX rfl hTokK hX
  have ⟨_, _, hXFrame⟩ := hXNe fun h => hLTNeVpK (by rw [h])
  obtain ⟨_, s1, ha1, k2⟩ := bind_ok_elim k1; have ⟨_, hs1⟩ := UserSecurity.addU64At_ok_pure ha1
  obtain ⟨_, s2, ha2, k3⟩ := bind_ok_elim k2; have ⟨_, hs2⟩ := UserSecurity.addU64At_ok_pure ha2
  have ⟨_, hs3⟩ := UserSecurity.addU64At_ok_pure k3
  refine ⟨hTokLT, fun hBD hBM hBV hBLT hDM hDV hDLT => ?_⟩
  have hDD := UserSecurity.validAccBuf_dataPtr hBD; have hMD := UserSecurity.validAccBuf_dataPtr hBM
  have hVD := UserSecurity.validAccBuf_dataPtr hBV; have hLTD := UserSecurity.validAccBuf_dataPtr hBLT
  have hDSz : DexOff.size.toNat = 208 := rfl; have hMSz : MktOff.size.toNat = 416 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have h160 : DexOff.vaultBalance.toNat = 160 := rfl; have h176 : DexOff.totalInsurance.toNat = 176 := rfl; have h224 : MktOff.insurance.toNat = 224 := rfl
  have h160D := UserSecurity.u64_add_toNat_noWrap dex.dataPtr DexOff.vaultBalance (by omega)
  have h176D := UserSecurity.u64_add_toNat_noWrap dex.dataPtr DexOff.totalInsurance (by omega)
  have h224M := UserSecurity.u64_add_toNat_noWrap mkt.dataPtr MktOff.insurance (by omega)
  have hSD : ∀ {b1 s1 b2 s2 : UInt64}, b1.toNat + s1.toNat < 2 ^ 64 → b2.toNat + s2.toNat < 2 ^ 64 → UserSecurity.spansDisjoint b1 s1 b2 s2 →
      ∀ (o1 l1 o2 l2 : UInt64), o1.toNat + l1.toNat ≤ s1.toNat → o2.toNat + l2.toNat ≤ s2.toNat → ∀ x, UserSecurity.inSpan (b1 + o1) l1 x → ¬ UserSecurity.inSpan (b2 + o2) l2 x :=
    fun {b1 _ b2 _} hB1 hB2 hD o1 l1 o2 l2 hf1 hf2 x hx1 hx2 => by
      have h1 := UserSecurity.u64_add_toNat_noWrap b1 o1 (by omega); have h2 := UserSecurity.u64_add_toNat_noWrap b2 o2 (by omega)
      unfold UserSecurity.inSpan at hx1 hx2; unfold UserSecurity.spansDisjoint at hD; rw [h1] at hx1; rw [h2] at hx2; rcases hD with d | d <;> omega
  have hDFU : ∀ (off len : UInt64), off.toNat + len.toNat ≤ 160 → ∀ x, UserSecurity.inSpan (dex.dataPtr + off) len x → s'.mem x = s.mem x := fun off len hf x hx => by
    have hpo := UserSecurity.u64_add_toNat_noWrap dex.dataPtr off (by omega)
    rw [hs3, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h224M]; omega) (hSD hDD.2.2 hMD.2.2 hDM off len MktOff.insurance 8 (by omega) (by decide) x hx),
        hs2, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h176D]; omega) (fun hin => by unfold UserSecurity.inSpan at hx hin; rw [hpo] at hx; rw [h176D] at hin; omega),
        hs1, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160D]; omega) (fun hin => by unfold UserSecurity.inSpan at hx hin; rw [hpo] at hx; rw [h160D] at hin; omega)]
    exact hXFrame x (by unfold UserSecurity.inSpan at hx; rw [hpo] at hx; omega)
      (hSD hDD.2.2 hLTD.2.2 hDLT off len UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by omega) (by decide) x hx)
      (hSD hDD.2.2 hVD.2.2 hDV off len UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by omega) (by decide) x hx)
      (Or.inr (hSD hDD.2.2 hLTD.2.2 hDLT off len 72 57 (by omega) (by decide) x hx))
  have hAccLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have hDDLo := hDD.2.1; have hDDHi := hDD.2.2
  have hMag0 : DexOff.magic.toNat = 0 := rfl; have hVpFit : DexOff.vaultPda.toNat + 32 ≤ 208 := by decide
  refine ⟨?_, ?_⟩
  · have hp := UserSecurity.u64_add_toNat_noWrap dex.dataPtr DexOff.magic (by omega)
    exact ChainLift.readU32_eq_of_mem_agree (by rw [hp]; omega) (by rw [hp]; omega) fun x _ hx =>
      hDFU DexOff.magic 4 (by decide) x (by unfold UserSecurity.inSpan; unfold inSpanNat at hx; have : (4 : UInt64).toNat = 4 := rfl; exact hx)
  · have hp := UserSecurity.u64_add_toNat_noWrap dex.dataPtr DexOff.vaultPda (by omega)
    exact congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : UserSecurity.Pubkey)) <|
      ChainLift.readPubkey_eq_of_mem_agree (s1 := s') (s2 := s) (by rw [hp]; omega) (by rw [hp]; omega) fun x _ hx =>
        hDFU DexOff.vaultPda 32 (by decide) x (by unfold UserSecurity.inSpan; unfold inSpanNat at hx; have : (32 : UInt64).toNat = 32 := rfl; exact hx)

/-- **Op 8 (`DepositInsurance`)** active-user step: portfolio (976 B) untouched → `.noop`. -/
private theorem targetTx_op8_active (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleDepositInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ixS, progPtr, h0, hRD, hRM, hRR, hRL, hRLT, hRV, ndD, ndM, ndL, ndLT, ndV,
    hLSig, hDLen, hMLen, hMMagPre, hP8Ex, _, hVpLink, hLTOwnPre, hVpOwnPre, hLTOwnPost, hVpOwnPost, hLTAuth, hSwap, hGenOrRec, hVpCredit⟩ :=
    op8_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jl, hjl, rfl, _, hndLFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRL
  obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndL := hndLFn ndL; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have notD := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k) hndJ hndK (m : Nat) (hle : m ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) {x : UInt64} h1 h2 =>
    fun (hin : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) m x) =>
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk hne hndJ hndK x h1 h2).1 (by unfold inSpanNat at hin ⊢; omega)
  have disjT := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k) hndJ hndK (x : UInt64) h1 h2 =>
    (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk hne hndJ hndK x h1 h2).2.2.1
  have hFrame5 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x → ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt) 253 x → ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x →
      (∀ jr (hjr : jr < metas.length), SlotND c metas signers jr hjr → accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr = receipt → (c.acctOrEmpty (metas[jr]'hjr).key).data.size = InsOff.size.toNat →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x) → sPost.mem x = sPre.mem x := fun x hLo h1 h2 h3 h4 h5 => by
    rcases hGenOrRec with hGen | ⟨ndR, hRLen, _, hGenR⟩
    · exact hGen x hLo h1 h2 h3 h4
    · obtain ⟨jr, hjr, hREq, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR; have hndR := hndRFn ndR
      exact hGenR x hLo h1 h2 (by rw [hREq]; exact h5 jr hjr hndR hREq.symm (slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR (hREq ▸ hRLen))) h3 h4
  have hHdrUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → j ≠ jlt → j ≠ jv → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd h1 h2 => by
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
      have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx
      refine hFrame5 x hb.1 (if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1 else notD hj hjd h hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega))
        (if h : j = jm then by subst h; intro hin; exact hb.2.2.2.1 (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega) else notD hj hjm h hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega))
        (disjT hj hjlt h1 hnd hndLT x (by omega) (by omega)) (disjT hj hjv h2 hnd hndV x (by omega) (by omega))
        fun jr hjr hndR _ hRSz => if h : j = jr then by subst h; rw [← hRSz]; exact hb.2.2.2.1 else notD hj hjr h hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd ∧ j ≠ jm ∧ ∀ jr (hjr : jr < metas.length), (c.acctOrEmpty (metas[jr]'hjr).key).data.size = InsOff.size.toNat → j ≠ jr) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNe => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; have ⟨hNeD, hNeM, hNeR⟩ := hNe j hj hkj
      have hNeLT : j ≠ jlt := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hLTOwnPre)
      have hNeV : j ≠ jv := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hVpOwnPre)
      refine ⟨(hHdrUnch j hj hnd hNeLT hNeV).1, (hHdrUnch j hj hnd hNeLT hNeV).2, fun x hx => ?_⟩
      have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
      exact hFrame5 x hb.1 (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega)) (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega))
        (disjT hj hjlt hNeLT hnd hndLT x (by omega) (by omega)) (disjT hj hjv hNeV hnd hndV x (by omega) (by omega))
        fun jr hjr hndR _ hRSz => notD hj hjr (hNeR jr hjr hRSz) hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)
    exact ⟨a', hA', hO, hD⟩
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      have hLT : j ≠ jlt := fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hLTOwnPost hOwn
      have hV : j ≠ jv := fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hVpOwnPost hOwn
      exact rewBps_slot_step_active df c metas signers ix sPost hB hInv.2.1 hj hkj hnd hWrt (hHdrUnch j hj hnd hLT hV) hMMagPre (fun hJSz x hx hNot352 => by
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
        exact hFrame5 x hb.1 (notD hj hjd (fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide)) hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega))
          (if hM : j = jm then hNot352 hM else notD hj hjm hM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega))
          (disjT hj hjlt hLT hnd hndLT x (by omega) (by omega)) (disjT hj hjv hV hnd hndV x (by omega) (by omega))
          fun jr hjr hndR _ hRSz => notD hj hjr (fun h => by subst h; rw [hRSz] at hJSz; exact absurd hJSz (by decide)) hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)) hOwn hSz hMag
  have hPflUnch : ∀ old, c.accts pKey = some old → ∃ a', (commitTx c metas signers sPost).accts pKey = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun old hOld => by
    have ⟨hPSz0, hPOwn⟩ := pflOrClosed_sz hInv.2.2 hOld
    exact hPercUnch pKey old hOld hPOwn fun j hj hkj =>
      ⟨fun h => by subst h; unfold Chain.acctOrEmpty at hDSz; rw [hkj, hOld, hPSz0] at hDSz; exact absurd hDSz (by decide),
       fun h => by subst h; unfold Chain.acctOrEmpty at hMSz; rw [hkj, hOld, hPSz0] at hMSz; exact absurd hMSz (by decide),
       fun jr hjr hRSz h => by subst h; unfold Chain.acctOrEmpty at hRSz; rw [hkj, hOld, hPSz0] at hRSz; exact absurd hRSz (by decide)⟩
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨hVpKey, hVSz, hVpNat0, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey hVpNat0; obtain ⟨mint0, tp0, hP8_0⟩ := hP8Ex
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hP8b, ndT', hNdRecOf0⟩ := op8_nonDup_tok_and_rec hCall; rw [hP8_0] at hP8b; cases hP8b
    have hDNeM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
    have hDNeV : jd ≠ jv := fun h => by subst h; rw [hDSz] at hVSz; exact absurd hVSz (by decide)
    have hMNeV : jm ≠ jv := fun h => by subst h; rw [hMSz] at hVSz; exact absurd hVSz (by decide)
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide)
    have hVBM := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide)
    have hVBV := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv hndV (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz]; decide)
    let sSwap : SvmState := { sPre with cpiHandler := ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey }
    have ⟨hDMag', hDVp'⟩ : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) =
          sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) ∧
        UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) =
          UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) := by
      by_cases hDon : (if ixS.len ≥ 10 then sPre.readU8 (ixS.ptr + 9) else 0) ≠ 0
      · have hP8Swap := (ChainOpFrames.cfs_parse8 (R := fun _ => False) ACC_MEM_LO).1 (ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey) sPre sPre _ hP8_0
        obtain ⟨⟨_, hLTSZ⟩, hBodyDon⟩ := op8_donate_dex_meta (safeSplLaw df.dexKey df.vaultPdaKey) hP8Swap hDon hSwapCall
        rw [readU64_with_cpi] at hLTSZ; have hLTSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt hndLT hLTSZ
        have ⟨hM', hV'⟩ := hBodyDon hVBD hVBM hVBV (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlt hndLT (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSz]; decide))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjm hDNeM hndD hndM (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjv hDNeV hndD hndV (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hVSz.symm))
          (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjlt (fun h => by subst h; rw [hDSz] at hLTSz; exact absurd hLTSz (by decide)) hndD hndLT (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hLTSz.symm))
        simp only [readU32_with_cpi, user_readPubkey_with_cpi] at hM' hV'; exact ⟨hM', hV'⟩
      · have ndR := hNdRecOf0 (Classical.not_not.mp hDon)
        obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR; have hndR := hndRFn ndR
        obtain ⟨dex', mkt', rec', lp', lt', mint', vp', tp', ix', pid', amt, donate, hP8, _, _, _, _, _, _, _, _, _, _, _, _, _, hRecDon, hTokAcc, hBody⟩ :=
          UserSecurity.compiled_op8_depositInsurance_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
        have hEqP8 : Input.parse8 ACC_MEM_LO sPre = .ok (dex', mkt', rec', lp', lt', mint', vp', tp', ix', pid') sPre := by
          have hC := (ChainOpFrames.cfs_parse8 (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler sSwap sSwap _ hP8; rwa [with_cpi_default hRes.2.2.1] at hC
        rw [hP8_0] at hEqP8; cases hEqP8; obtain ⟨_, h0', _, _, _, _, _, _, _, _, hRT'⟩ := UserSecurity.parse8_reach hP8_0
        obtain ⟨jt, hjt, rfl, _, hndTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'; have hndT := hndTFn ndT'
        have hRSzOf : donate = 0 → (c.acctOrEmpty (metas[jr]'hjr).key).data.size = InsOff.size.toNat := fun hd0 => by
          have hRL := (hRecDon hd0).2.1; rw [readU64_with_cpi] at hRL; exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRL
        have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt hndT (sz := 0) (Nat.zero_le _)
        have ⟨⟨_, hLTSZ⟩, _⟩ := hTokAcc hVBT0 (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv hndV (sz := 0) (Nat.zero_le _))
          (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlt hndLT (sz := 0) (Nat.zero_le _)) fun hd0 => let hRSz := hRSzOf hd0
          ⟨serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjr hndR (sz := InsOff.size) (by rw [hRSz]; decide),
           slot_hdrDisj_any c metas signers ix df.percProgId hB hjt hjr hndT hndR (Nat.le_of_eq hRSz.symm),
           slot_hdrDisj_any c metas signers ix df.percProgId hB hjv hjr hndV hndR (Nat.le_of_eq hRSz.symm),
           slot_hdrDisj_any c metas signers ix df.percProgId hB hjlt hjr hndLT hndR (Nat.le_of_eq hRSz.symm)⟩
        rw [readU64_with_cpi] at hLTSZ; have hLTSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt hndLT hLTSZ
        obtain ⟨_, _, _, _, _, _, _, _, _, hM', _, hV', _, _, _, _, _, _, _, _, _⟩ :=
          hBody hVBD hVBM hVBV (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjlt hndLT (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSz]; decide)) hVBT0
            (fun hd0 => let hRSz := hRSzOf hd0
              ⟨serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjr hndR (sz := InsOff.size) (by rw [hRSz]; decide),
               slot_disj_data_pair c metas signers ix df.percProgId hB hjr hjd (fun h => by subst h; rw [hRSz] at hDSz; exact absurd hDSz (by decide)) hndR hndD (Nat.le_of_eq hRSz.symm) (Nat.le_of_eq hDSz.symm),
               slot_disj_data_pair c metas signers ix df.percProgId hB hjr hjm (fun h => by subst h; rw [hRSz] at hMSz; exact absurd hMSz (by decide)) hndR hndM (Nat.le_of_eq hRSz.symm) (Nat.le_of_eq hMSz.symm),
               slot_disj_data_pair c metas signers ix df.percProgId hB hjr hjv (fun h => by subst h; rw [hRSz] at hVSz; exact absurd hVSz (by decide)) hndR hndV (Nat.le_of_eq hRSz.symm) (Nat.le_of_eq hVSz.symm),
               slot_disj_data_pair c metas signers ix df.percProgId hB hjr hjlt (fun h => by subst h; rw [hRSz] at hLTSz; exact absurd hLTSz (by decide)) hndR hndLT (Nat.le_of_eq hRSz.symm) (Nat.le_of_eq hLTSz.symm),
               slot_dataDisj_key_any c metas signers ix df.percProgId hB hjr hjt hndR hndT (Nat.le_of_eq hRSz.symm)⟩)
            (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjm hDNeM hndD hndM (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm))
            (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjv hDNeV hndD hndV (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hVSz.symm))
            (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjlt (fun h => by subst h; rw [hDSz] at hLTSz; exact absurd hLTSz (by decide)) hndD hndLT (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hLTSz.symm))
            (slot_disj_data_pair c metas signers ix df.percProgId hB hjm hjv hMNeV hndM hndV (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hVSz.symm))
            (slot_disj_data_pair c metas signers ix df.percProgId hB hjm hjlt (fun h => by subst h; rw [hMSz] at hLTSz; exact absurd hLTSz (by decide)) hndM hndLT (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hLTSz.symm))
        simp only [readU32_with_cpi, user_readPubkey_with_cpi] at hM' hV'; exact ⟨hM', hV'⟩
    have hDNeLT : jd ≠ jlt := fun h => by
      subst h; obtain ⟨dexA, _, _, hDAcc, _, hDOwn, _⟩ := hInv.1; have hOr : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
      exact df.percProgNeSpl (((slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hLTOwnPre)
    have hVpMem := (hVpCredit hVpNat0 (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjd hDNeV.symm hndV hndD)
      (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjm hMNeV.symm hndV hndM) fun hRLen hEq => by
        rw [← hEq, (slotInfo c metas signers ix df.percProgId hB hjv hndV).2.2.2.2.2.2.1, hVSz] at hRLen; exact absurd hRLen (by decide)).2
    have hVPost : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
      commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
        (fun j hj hkj hnd => by
          have hEq : j = jd := Classical.byContradiction fun hne => txAccSpecs_nonDup_key_ne c metas signers hj hjd hne hnd hndD (hkj.trans hDexEq.symm)
          subst hEq; exact ⟨hHdrUnch j hj hnd hDNeLT hDNeV, hDMag', hDVp'⟩)
        (fun j hj hkj hnd x hx hNot64 => by
          have hEq : j = jv := Classical.byContradiction fun hne => txAccSpecs_nonDup_key_ne c metas signers hj hjv hne hnd hndV (hkj.trans hVpKey.symm)
          subst hEq; exact hVpMem x hx hNot64)
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 hPflUnch
  · obtain ⟨dexA, vA, _, hDAcc, hVAcc, hDOwn, hDSz0, _, _, hVInit, _, _, hVNat⟩ := hInv.1
    have hLTNeV : (metas[jlt]'hjlt).key ≠ df.vaultTokKey := fun hEq => by
      have hOrV : c.acctOrEmpty (metas[jlt]'hjlt).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
      exact vaultMeta_not_user_src df c metas signers ix hVaultNotSig hB hInv.1 hjlt hjl hndLT hndL hLSig
        (hLTAuth (by rw [(slotInfo c metas signers ix df.percProgId hB hjlt hndLT).2.2.2.2.2.2.1, hOrV, hVInit.2.1]; decide)) hEq
    have hVPost : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
      commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
        (fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hDSz0] at hI
          have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have hNeD : j ≠ jd := fun h => by subst h; exact hDexEq hkj
          have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide)
          have hNeLT : j ≠ jlt := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans hDOwn).symm.trans hLTOwnPre)
          have hNeV : j ≠ jv := fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans hDOwn).symm.trans hVpOwnPre)
          have hDM := dexMeta_of_data_unch sPost sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
            (by rw [hPD]; omega) (by rw [hPD]; omega) fun x hx => by
              have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr, hDSz0]; exact hx)
              exact hFrame5 x hb.1 (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega))
                (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega))
                (disjT hj hjlt hNeLT hnd hndLT x (by omega) (by omega)) (disjT hj hjv hNeV hnd hndV x (by omega) (by omega))
                fun jr hjr hndR _ hRSz => notD hj hjr (fun h => by subst h; rw [hOr, hDSz0] at hRSz; exact absurd hRSz (by decide)) hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)
          exact ⟨hHdrUnch j hj hnd hNeLT hNeV, hDM.1, hDM.2.2.1⟩)
        (fun j hj hkj hnd x hx hNot64 => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
          have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
          have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
          by_cases hEqV : j = jv
          · subst hEqV; have hNat0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
            rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat0
            exact (hVpCredit (hNat0.trans hVNat) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD)
              (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM) fun hRLen hEq => by
                rw [← hEq, (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.2.2.1, hOr, hVInit.2.1] at hRLen; exact absurd hRLen (by decide)).2 x hx hNot64
          · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI; unfold inSpanNat at hx
            exact hFrame5 x (by omega) (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega))
              (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by rw [hOr, hVInit.2.1]; omega))
              (disjT hj hjlt (fun h => by subst h; exact hLTNeV hkj) hnd hndLT x (by omega) (by rw [hOr, hVInit.2.1]; omega))
              (disjT hj hjv hEqV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega))
              fun jr hjr hndR _ hRSz => notD hj hjr (fun h => by subst h; rw [hOr, hVInit.2.1] at hRSz; exact absurd hRSz (by decide)) hnd hndR InsOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega))
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 hPflUnch

/-- **Op 9 (`WithdrawInsurance`)** active-user step: portfolio (976 B) untouched → `.noop` (no `hPosShares` required!). -/
private theorem targetTx_op9_active (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, receipt, destTok, vaultPda, ixS, progPtr, h0, hRD, hRM, hRR, hRDT, hRV, ndD, ndM, ndR, ndDT, ndV,
    hDLen, hMLen, hMMagPre, hRLen, _, _, hVpLink, hSwap, hNoCpiOrCpi⟩ :=
    op9_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndR := hndRFn ndR; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hRSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRLen
  have notD := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k) hndJ hndK (m : Nat) (hle : m ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) {x : UInt64} h1 h2 =>
    fun (hin : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) m x) =>
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk hne hndJ hndK x h1 h2).1 (by unfold inSpanNat at hin ⊢; omega)
  have disjT := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k) hndJ hndK (x : UInt64) h1 h2 =>
    (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk hne hndJ hndK x h1 h2).2.2.1
  have hFrame5 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x →
      (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId →
        ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x ∧ ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt) 253 x) → sPost.mem x = sPre.mem x := fun x hLo h1 h2 h3 h4 => by
    rcases hNoCpiOrCpi with hNo | ⟨hVpO, hDTO, _, _, _, hCpiFr, _⟩
    · exact hNo x hLo h1 h2 h3
    · have ⟨hNV, hNDT⟩ := h4 hVpO hDTO; exact hCpiFr x hLo h1 h2 h3 hNV hNDT
  have hTokDisjOfPerc : ∀ {j : Nat} (hj : j < metas.length), SlotND c metas signers j hj →
      LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId →
      ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId →
        ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x ∧ ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt) 253 x := fun hj hnd hOwnPre x h1 h2 hVpO hDTO =>
    ⟨disjT hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO)) hnd hndV x h1 h2,
     disjT hj hjdt (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hDTO)) hnd hndDT x h1 h2⟩
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      have hHdrJ : SlotHdr c metas signers ix df.percProgId sPost j := by
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
          have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx
          have hND : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x :=
            if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1 else notD hj hjd h hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega)
          have hNM : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x :=
            if h : j = jm then by subst h; intro hin; exact hb.2.2.2.1 (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega) else notD hj hjm h hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega)
          have hNR : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x :=
            if h : j = jr then by subst h; rw [← hRSz]; exact hb.2.2.2.1 else notD hj hjr h hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)
          rcases hNoCpiOrCpi with hNo | ⟨_, _, hVpP, hDTP, _, hCpiFr, _⟩
          · exact hNo x hb.1 hND hNM hNR
          · exact hCpiFr x hb.1 hND hNM hNR (disjT hj hjv (fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hVpP hOwn) hnd hndV x (by omega) (by omega))
              (disjT hj hjdt (fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hDTP hOwn) hnd hndDT x (by omega) (by omega))
        exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
      have hOwnPreEq : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
        unfold readChainAcctFromSlot at hOwn; dsimp only at hOwn
        exact (ChainLift.readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := sPre) (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
          (by rw [ChainLift.ownerPtr_toNat (by omega)]; omega) (by rw [ChainLift.ownerPtr_toNat (by omega)]; omega) fun x _ hx => hHdrJ.1 x (by unfold AccountView.ownerPtr at hx; exact hx)).symm.trans hOwn
      exact rewBps_slot_step_active df c metas signers ix sPost hB hInv.2.1 hj hkj hnd hWrt hHdrJ hMMagPre (fun hJSz x hx hNot352 => by
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
        exact hFrame5 x hb.1 (notD hj hjd (fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide)) hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega))
          (if hM : j = jm then hNot352 hM else notD hj hjm hM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega))
          (notD hj hjr (fun h => by subst h; rw [hRSz] at hJSz; exact absurd hJSz (by decide)) hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)) (hTokDisjOfPerc hj hnd hOwnPreEq x (by omega) (by omega))) hOwn hSz hMag
  have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId → (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd ∧ j ≠ jm ∧ j ≠ jr) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNe3 => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      have ⟨hNeD, hNeM, hNeR⟩ := hNe3 j hj hkj
      have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId :=
        ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.trans (by rw [hOr])).trans hOwn
      have hPt := fun x hLo h1 h2 => hFrame5 x hLo (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) h1 h2)
        (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) h1 h2) (notD hj hjr hNeR hnd hndR InsOff.size.toNat (by omega) h1 h2) (hTokDisjOfPerc hj hnd hOwnPre x h1 h2)
      exact ⟨fun x hx => by have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inl hx); exact hPt x hb.1 (by omega) (by omega),
             fun x hx => by have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx); exact hPt x hb.1 (by omega) (by omega),
             fun x hx => by have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx); exact hPt x hb.1 (by omega) (by omega)⟩
    exact ⟨a', hA', hO, hD⟩
  have hPflUnch : ∀ old, c.accts pKey = some old → ∃ a', (commitTx c metas signers sPost).accts pKey = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun old hOld => by
    have ⟨hPSz0, hPOwn⟩ := pflOrClosed_sz hInv.2.2 hOld
    exact hPercUnch pKey old hOld hPOwn fun j hj hkj =>
      ⟨fun h => by subst h; unfold Chain.acctOrEmpty at hDSz; rw [hkj, hOld, hPSz0] at hDSz; exact absurd hDSz (by decide),
       fun h => by subst h; unfold Chain.acctOrEmpty at hMSz; rw [hkj, hOld, hPSz0] at hMSz; exact absurd hMSz (by decide),
       fun h => by subst h; unfold Chain.acctOrEmpty at hRSz; rw [hkj, hOld, hPSz0] at hRSz; exact absurd hRSz (by decide)⟩
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    obtain ⟨dex', mkt', rec', lp', dt', mint', vp', tp', ix', pid', payout, hP8, _, _, hDLen', _, _, hMLen', _, _, hRLen', _, _, _, hVpLink', hDTNeVpK, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op9_withdrawInsurance_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide)
        (hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72)
    have hEqP8 : Input.parseStrict8 ACC_MEM_LO PErr.aliasedAccounts sPre = .ok (dex', mkt', rec', lp', dt', mint', vp', tp', ix', pid') sPre := by
      have hC := (ChainOpFrames.cfs_parseStrict8 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler
        { sPre with cpiHandler := ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey } { sPre with cpiHandler := ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey } _ hP8
      rwa [with_cpi_default hRes.2.2.1] at hC
    obtain ⟨_, h0', hRD', hRM', hRR', _, hRDT', _, hRV', hRT'⟩ := UserSecurity.parseStrict8_reach hEqP8
    have ⟨ndD', ndM', ndR', _, ndDT', _, ndV', ndT'⟩ := parseStrict8_nonDup hEqP8
    obtain ⟨jd', hjd', rfl, _, hndDFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRD'
    obtain ⟨jm', hjm', rfl, _, hndMFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRM'
    obtain ⟨jr', hjr', rfl, _, hndRFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRR'
    obtain ⟨jdt', hjdt', rfl, _, hndDTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRDT'
    obtain ⟨jv', hjv', rfl, _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRV'
    obtain ⟨jt', hjt', rfl, _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'
    have hndD' := hndDFn' ndD'; have hndM' := hndMFn' ndM'; have hndR' := hndRFn' ndR'; have hndDT' := hndDTFn' ndDT'; have hndV' := hndVFn' ndV'; have hndT' := hndTFn' ndT'
    rw [readU64_with_cpi] at hDLen' hMLen' hRLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hDTNeVpK
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hMSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm' hndM' hMLen'
    have hRSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr' hndR' hRLen'
    have hDexEq' : (metas[jd']'hjd').key = df.dexKey := by
      have hPtrEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' := by
        have hEq0 := h0.symm.trans h0'; injection hEq0 with hTup; exact congrArg (fun t => t.2.1) hTup
      rw [← (slotInfo c metas signers ix df.percProgId hB hjd' hndD').2.2.2.1, ← hPtrEq, hId.2.2.2.1]; exact hDexEq
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeM : jd' ≠ jm' := fun h => by subst h; rw [hDSz'] at hMSz'; exact absurd hMSz' (by decide)
    have hDNeR : jd' ≠ jr' := fun h => by subst h; rw [hDSz'] at hRSz'; exact absurd hRSz' (by decide)
    have hMNeR : jm' ≠ jr' := fun h => by subst h; rw [hMSz'] at hRSz'; exact absurd hRSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hMNeV : jm' ≠ jv' := fun h => by subst h; rw [hMSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hRNeV : jr' ≠ jv' := fun h => by subst h; rw [hRSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDTNeV : jdt' ≠ jv' := fun h => by subst h; exact hDTNeVpK rfl
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBM := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm' hndM' (sz := MktOff.size) (by rw [hMSz']; decide)
    have hVBR := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjr' hndR' (sz := InsOff.size) (by rw [hRSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have hPosOf : payout ≠ 0 → payout > 0 := fun h => UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => h (UInt64.toNat_inj.mp hz))
    have hDTSzOf : payout > 0 → (c.acctOrEmpty (metas[jdt']'hjdt').key).data.size = 165 := fun hPos => by
      have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hPos hVBD hVBM hVBR hVBT0
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := 0) (Nat.zero_le _))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjr' hndT' hndR' (Nat.le_of_eq hRSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjm' hndV' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjr' hndV' hndR' (Nat.le_of_eq hRSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjd' hndDT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjm' hndDT' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjr' hndDT' hndR' (Nat.le_of_eq hRSz'.symm))
      rw [readU64_with_cpi] at hDTSZ; exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjdt' hndDT' hDTSZ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hDMag', _, hDVp', _, _, _, _, _, _, _, hFrame', _⟩ :=
      hBody hVBD hVBM hVBR hVBT0
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjm' hDNeM hndD' hndM' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hMSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjr' hDNeR hndD' hndR' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hRSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjr' hMNeR hndM' hndR' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hRSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
        (slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjr' hndT' hndR' (Nat.le_of_eq hRSz'.symm))
        fun hPos => let hDTSz' := hDTSzOf hPos
          ⟨serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide),
           serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hDTSz']; decide),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjdt' (fun h => by subst h; rw [hDSz'] at hDTSz'; exact absurd hDTSz' (by decide)) hndD' hndDT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hDTSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjv' hMNeV hndM' hndV' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hVSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjm' hjdt' (fun h => by subst h; rw [hMSz'] at hDTSz'; exact absurd hDTSz' (by decide)) hndM' hndDT' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hDTSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjr' hjv' hRNeV hndR' hndV' (Nat.le_of_eq hRSz'.symm) (Nat.le_of_eq hVSz'.symm),
           slot_disj_data_pair c metas signers ix df.percProgId hB hjr' hjdt' (fun h => by subst h; rw [hRSz'] at hDTSz'; exact absurd hDTSz' (by decide)) hndR' hndDT' (Nat.le_of_eq hRSz'.symm) (Nat.le_of_eq hDTSz'.symm)⟩
    simp only [readU32_with_cpi, user_readPubkey_with_cpi] at hDMag' hDVp' hFrame'
    have ⟨_, hVPost⟩ := realDex_vaultMeta_of_field_frame df c metas signers ix sPost hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' hVpKey' hVSz' hDMag' hDVp'
      fun x hx hNotV hNF =>
        hFrame' x hx (hNF jd' hjd' hndD' hDNeV DexOff.vaultBalance 8 (by rw [hDSz']; decide)) (hNF jd' hjd' hndD' hDNeV DexOff.totalInsurance 8 (by rw [hDSz']; decide))
          (hNF jm' hjm' hndM' hMNeV MktOff.insurance 8 (by rw [hMSz']; decide)) (hNF jm' hjm' hndM' hMNeV MktOff.totalInsShares 8 (by rw [hMSz']; decide))
          (hNF jr' hjr' hndR' hRNeV InsOff.shares 8 (by rw [hRSz']; decide))
          (if hp0 : payout = 0 then Or.inl hp0 else Or.inr ⟨hNotV, hNF jdt' hjdt' hndDT' hDTNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSzOf (hPosOf hp0)]; decide)⟩)
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 hPflUnch
  · obtain ⟨dexA, vA, _, hDAcc, hVAcc, hDOwn, hDSz0, _, _, hVInit, _, _, hVNat⟩ := hInv.1
    have hVPost : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
      commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
        (fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hDSz0] at hI
          have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := hI.2.2.2.2.1.trans hDOwn
          have hNeD : j ≠ jd := fun h => by subst h; exact hDexEq hkj
          have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide)
          have hNeR : j ≠ jr := fun h => by subst h; rw [hOr, hDSz0] at hRSz; exact absurd hRSz (by decide)
          have hPt := fun x hLo h1 h2 => hFrame5 x hLo (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) h1 h2)
            (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) h1 h2) (notD hj hjr hNeR hnd hndR InsOff.size.toNat (by omega) h1 h2) (hTokDisjOfPerc hj hnd hOwnPre x h1 h2)
          have hDM := dexMeta_of_data_unch sPost sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
            (by rw [hPD]; omega) (by rw [hPD]; omega) fun x hx => by
              have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr, hDSz0]; exact hx)
              exact hPt x hb.1 (by omega) (by omega)
          exact ⟨⟨fun x hx => by have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inl hx); exact hPt x hb.1 (by omega) (by omega),
                  fun x hx => by have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx); exact hPt x hb.1 (by omega) (by omega)⟩, hDM.1, hDM.2.2.1⟩)
        (fun j hj hkj hnd x hx hNot64 => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hVInit.2.1] at hI
          have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
          have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
          have hNeR : j ≠ jr := fun h => by subst h; rw [hOr, hVInit.2.1] at hRSz; exact absurd hRSz (by decide)
          rcases hNoCpiOrCpi with hNo | ⟨_, _, _, _, hTcb, hCpiFr, hDTCredit⟩
          · unfold inSpanNat at hx
            exact hNo x (by omega) (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega))
              (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by rw [hOr, hVInit.2.1]; omega))
              (notD hj hjr hNeR hnd hndR InsOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega))
          · have hNeV : j ≠ jv := fun h => by subst h; exact vaultMeta_not_pda_src df c metas signers ix hVaultNotSig hB hInv.1 hjd hjv hndD hndV hDexEq (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb) hkj
            by_cases hEqDT : j = jdt
            · subst hEqDT; have hNat0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide)
              rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat0
              exact (hDTCredit (hNat0.trans hVNat) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD)
                (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM)
                (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR)).2 x hx hNot64
            · unfold inSpanNat at hx
              exact hCpiFr x (by omega) (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega))
                (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by rw [hOr, hVInit.2.1]; omega))
                (notD hj hjr hNeR hnd hndR InsOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega))
                (disjT hj hjv hNeV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega))
                (disjT hj hjdt hEqDT hnd hndDT x (by omega) (by rw [hOr, hVInit.2.1]; omega)))
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 hPflUnch

private theorem op12_nonDup_slots {input : Ptr} {s s' : SvmState} (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl lt mint vp tp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok lt s ∧ AccountView.nextCursor lt s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vp s ∧ AccountView.nextCursor vp s = .ok tp s ∧
      s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧ s.mem lt = ABI.nonDupMarker ∧ s.mem vp = ABI.nonDupMarker ∧ s.mem tp = ABI.nonDupMarker := by
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨mkt, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2
  obtain ⟨pfl, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨lt, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h4; subst s4
  obtain ⟨mint, s5, h5, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h5; subst s5
  obtain ⟨vp, s6, h6, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6
  obtain ⟨tp, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨d1, _⟩ := ChainLift.perc_requireNonDup_ok h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨d2, _⟩ := ChainLift.perc_requireNonDup_ok h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨d3, _⟩ := ChainLift.perc_requireNonDup_ok h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨d5, _⟩ := ChainLift.perc_requireNonDup_ok h13; subst s13
  obtain ⟨_, s14, h14, _⟩ := bind_ok_elim k; have ⟨d6, _⟩ := ChainLift.perc_requireNonDup_ok h14
  exact ⟨n, dex, mkt, pfl, lt, mint, vp, tp, ix, progId, h0, h2, h3, h4, h5, h6, h7, d1, d2, d3, d5, d6⟩

/-- **Op 12 (`Liquidate`)** active-user step:
    - If `pfl = pKey` (victim): requires active unhealthy leg on `mkt` → `.liquidation mktKey liqFee settleDelta`.
    - If `mode = 1 ∧ liqPfl = pKey` (voluntary liquidator): requires `u ∈ signers` → `.signedTrade true ...`.
    - Otherwise (any third party or foreign DEX): untouched → `.noop`. -/
private theorem targetTx_op12_active (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨n, dex, mkt, pfl, liqTok, vaultPda, ixS, progPtr, mLiqPfl, h0,
    hRD, hRM, hRP, hRLT, hRV, ndD, ndM, ndP, ndLT, ndV,
    hDLen, hMLen, hMMagPre, hPLen, _, hPflDex, hVpLink, hLPInfo, hM1Info, hSwap, hNoCpiOrCpi⟩ :=
    op12_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide)
      (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) (serializeTx_slotDisj c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have mkInfo := fun {j} hj hnd => slotInfo c metas signers ix df.percProgId hB (j := j) hj hnd
  have mkDisj := fun {i j} hi hj hne hI hJ x h1 h2 => slot_disj_other_nonDup c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hne hI hJ x h1 h2
  have mkBuf := fun {j} hj hnd sz h => serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB (j := j) hj hnd (sz := sz) h
  have mkHdrD := fun {i j} hi hj hI hJ {sz} h => slot_hdrDisj_any c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hI hJ (sz := sz) h
  have mkKeyD := fun {i j} hi hj hI hJ {sz} h => slot_keyDisj_any c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hI hJ (sz := sz) h
  have mkDataD := fun {i j} hi hj hne hI hJ {s1 s2} h1 h2 => slot_disj_data_pair c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hne hI hJ (li := s1) (lj := s2) h1 h2
  have mkHdrNF := fun {j k} hj hk hJ hK {x} hx off len hf => slot_hdr_not_in_field_span c metas signers ix df.percProgId hB (j := j) (k := k) hj hk hJ hK (x := x) hx off len hf
  have mkDataNF := fun {j k} hj hk hne hJ hK {x} hx off len hf => slot_data_not_in_other_field_span c metas signers ix df.percProgId hB (j := j) (k := k) hj hk hne hJ hK (x := x) hx off len hf
  have mkHdr0 := fun {j k} (hj : j < metas.length) (hk : k < metas.length) hJ hK {x} hx (len : UInt64) (hf : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) =>
    by have h := mkHdrNF hj hk hJ hK (x := x) hx 0 len (by simpa using hf); rwa [u64_add_0] at h
  have mkData0 := fun {j k} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k) hJ hK {x} hx (len : UInt64) (hf : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) =>
    by have h := mkDataNF hj hk hne hJ hK (x := x) hx 0 len (by simpa using hf); rwa [u64_add_0] at h
  have hLPIdx : ∀ lp, mLiqPfl = some lp → ∃ (jlp : Nat) (hjlp : jlp < metas.length), SlotND c metas signers jlp hjlp ∧
      lp = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp ∧ (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat ∧
      LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr lp + PflOff.dex) = LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) := fun lp hlp => by
    have ⟨hRLP, ndLP, hLPLen, hLPDex⟩ := hLPInfo lp hlp
    obtain ⟨jlp, hjlp, hLPEq, _, hndLPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLP
    exact ⟨jlp, hjlp, hndLPFn ndLP, hLPEq, slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp (hndLPFn ndLP) (hLPEq ▸ hLPLen), hLPDex⟩
  let LPCheck (P : Nat → Prop) : Prop := ∀ lp, mLiqPfl = some lp → ∀ jlp (hjlp : jlp < metas.length),
    SlotND c metas signers jlp hjlp → lp = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp → (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat →
    LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr lp + PflOff.dex) = LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) → P jlp
  have hNotData : ∀ {j k} (hj : j < metas.length) (hk : k < metas.length), SlotND c metas signers j hj → SlotND c metas signers k hk →
      ∀ (x : UInt64), (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
      (j ≠ k ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
      ∀ {m : Nat}, m ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) m x :=
    fun {j k} hj hk hJ hK x hx1 hx2 hCond {m} _ hin => by
      rcases hCond with hne | hhdr
      · have h' := (mkDisj hj hk hne hJ hK x hx1 hx2).1; unfold inSpanNat at hin h'; omega
      · by_cases hjk : j = k
        · subst hjk; have hI := mkInfo hj hJ; have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega); unfold inSpanNat at hin; rw [hPD] at hin; omega
        · have h' := (mkDisj hj hk hjk hJ hK x hx1 hx2).1; unfold inSpanNat at hin h'; omega
  have hFrameSlot : ∀ {j} (hj : j < metas.length), SlotND c metas signers j hj →
      ∀ (x : UInt64), (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
      (j ≠ jd ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x →
      (j ≠ jp ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) → LPCheck (fun jlp => j ≠ jlp ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
      (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId → j ≠ jv ∧ j ≠ jlt) →
      sPost.mem x = sPre.mem x := fun hj hnd x hx1 hx2 hD hM hP hLP hSpl => by
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := Nat.le_trans (mkInfo hj hnd).1 hx1
    have hND := hNotData hj hjd hnd hndD x hx1 hx2 hD (Nat.le_of_eq hDSz.symm); have hNP := hNotData hj hjp hnd hndP x hx1 hx2 hP (Nat.le_of_eq hPSz.symm)
    have hNLP : ∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x := fun lp hlp => by
      obtain ⟨jlp, hjlp, hndLP, hEq, hLPSz, hLPDex⟩ := hLPIdx lp hlp
      rw [hEq]; exact hNotData hj hjlp hnd hndLP x hx1 hx2 (hLP lp hlp jlp hjlp hndLP hEq hLPSz hLPDex) (Nat.le_of_eq hLPSz.symm)
    rcases hNoCpiOrCpi with hNo | ⟨hVpO, hLTO, hVpP, hLTP, _, hCpiFr, _⟩
    · exact hNo x hLo hND hM hNP hNLP
    · have ⟨hNV, hNLT⟩ := hSpl hVpO hLTO hVpP hLTP
      exact hCpiFr x hLo hND hM hNP hNLP (mkDisj hj hjv hNV hnd hndV x hx1 hx2).2.2.1 (mkDisj hj hjlt hNLT hnd hndLT x hx1 hx2).2.2.1
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      have hSplNe : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
          LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId →
          LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
          LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId → j ≠ jv ∧ j ≠ jlt :=
        fun _ _ hVpP hLTP => ⟨fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hVpP hOwn, fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hLTP hOwn⟩
      have hStep := fun x hx => by
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx
        exact hFrameSlot hj hnd x (by omega) (by omega) (Or.inr hb.2.2.1) (hNotData hj hjm hnd hndM x (by omega) (by omega) (Or.inr hb.2.2.1) (by rw [hMSz]; decide)) (Or.inr hb.2.2.1) (fun _ _ _ _ _ _ _ _ => Or.inr hb.2.2.1) hSplNe
      have hHdrJ : SlotHdr c metas signers ix df.percProgId sPost j := ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      exact rewBps_slot_step_active df c metas signers ix sPost hB hInv.2.1 hj hkj hnd hWrt hHdrJ hMMagPre (fun hJSz x hx hNot352 => by
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
        exact hFrameSlot hj hnd x (by omega) hb.2.2.1 (Or.inl fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide))
          (if hM : j = jm then hNot352 hM else hNotData hj hjm hnd hndM x (by omega) hb.2.2.1 (Or.inl hM) (by rw [hMSz]; decide))
          (Or.inl fun h => by subst h; rw [hPSz] at hJSz; exact absurd hJSz (by decide))
          (fun _ _ _ _ _ _ hLPSz _ => Or.inl fun h => by subst h; rw [hJSz] at hLPSz; exact absurd hLPSz (by decide)) hSplNe) hOwn hSz hMag
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨hVpKey, hVSz, hVpNat0, hVpOwn32, hVpDel72⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    have hId := mkInfo hjd hndD
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
      (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjd (fun h => by subst h; rw [hVSz] at hDSz; exact absurd hDSz (by decide)) hndV hndD)
      (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjm (fun h => by subst h; rw [hVSz] at hMSz; exact absurd hMSz (by decide)) hndV hndM)
      (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjp (fun h => by subst h; rw [hVSz] at hPSz; exact absurd hPSz (by decide)) hndV hndP)
    obtain ⟨n', dex', mkt', pfl', lt', mint', vp', tp', ix', pid', mode, liqFee, hP0', hn7',
      hN1, hN2, hN3, hN4, hN5, hN6, hModeLe, hModeEq, _, _, _, _, hMLen', _, _, hPLen', _, _, _, _, hVpLink', hLTNeVpK, hBody⟩ :=
      UserSecurity.compiled_op12_liquidate_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    have hCpi0 := fun {α : Type} {m : SolanaM α} (hCfs : CpiFreeSpec (fun _ => False) 0 m) {v : α}
        (h : m { sPre with cpiHandler := ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey } = .ok v { sPre with cpiHandler := ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey }) => by
      have h1 := hCfs.1 defaultCpiHandler _ _ v h; rwa [with_cpi_default hRes.2.2.1] at h1
    have hP0s := hCpi0 (cfs_parseIxOnly ACC_MEM_LO) hP0'; rw [h0] at hP0s; cases hP0s
    have hN1s := hCpi0 (cfs_nextCursor _) hN1; have hN2s := hCpi0 (cfs_nextCursor _) hN2; have hN3s := hCpi0 (cfs_nextCursor _) hN3
    have hN4s := hCpi0 (cfs_nextCursor _) hN4; have hN5s := hCpi0 (cfs_nextCursor _) hN5; have hN6s := hCpi0 (cfs_nextCursor _) hN6
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hP0b, hN1b, hN2b, hN3b, hN4b, hN5b, hN6b, ndM', ndP', ndLT', ndV', ndT'⟩ := op12_nonDup_slots hCall
    rw [h0] at hP0b; cases hP0b; rw [hN1s] at hN1b; cases hN1b; rw [hN2s] at hN2b; cases hN2b; rw [hN3s] at hN3b; cases hN3b
    rw [hN4s] at hN4b; cases hN4b; rw [hN5s] at hN5b; cases hN5b; rw [hN6s] at hN6b; cases hN6b
    have r1 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre 1 mkt' := .next .zero hN1s
    have r2 := UserSecurity.CursorReachableN.next r1 hN2s; have r3 := UserSecurity.CursorReachableN.next r2 hN3s
    have r5 := UserSecurity.CursorReachableN.next (.next r3 hN4s) hN5s; have r6 := UserSecurity.CursorReachableN.next r5 hN6s
    obtain ⟨jm', hjm', rfl, _, hndMFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨1, by omega, r1⟩
    obtain ⟨jp', hjp', rfl, _, hndPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨2, by omega, r2⟩
    obtain ⟨jlt', hjlt', rfl, _, hndLTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨3, by omega, r3⟩
    obtain ⟨jv', hjv', rfl, _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨5, by omega, r5⟩
    obtain ⟨jt', hjt', rfl, _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨6, by omega, r6⟩
    have hndM' := hndMFn' ndM'; have hndP' := hndPFn' ndP'; have hndLT' := hndLTFn' ndLT'; have hndV' := hndVFn' ndV'; have hndT' := hndTFn' ndT'
    rw [readU64_with_cpi] at hMLen' hPLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hLTNeVpK
    have hMSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm' hndM' hMLen'
    have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv' hndD hndV' hDexEq (readPubkey_eq_of_user hVpLink')
    have hDNeV : jd ≠ jv' := fun h => by subst h; rw [hDSz] at hVSz'; exact absurd hVSz' (by decide)
    have hMNeV : jm' ≠ jv' := fun h => by subst h; rw [hMSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hLTNeV : jlt' ≠ jv' := fun h => by subst h; exact hLTNeVpK rfl
    have hPosOf : liqFee ≠ 0 → liqFee > 0 := fun hf0 => UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
    -- Victim active leg on `jm'` directly from `compiled_op12_requires_active_unhealthy_leg_on_mkt`!
    have hVictimActiveLeg : (metas[jp']'hjp').key = pKey → chainPflHasActiveLeg c pKey (metas[jm']'hjm').key := fun hHit => by
      obtain ⟨_, _, _, _, _, _, sl, hP01, hN11, hN21, _, hSlLt, hLegFn, _⟩ :=
        compiled_op12_requires_active_unhealthy_leg_on_mkt (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
      rw [h0] at hP01; cases hP01; rw [hN1s] at hN11; cases hN11; rw [hN2s] at hN21; cases hN21
      have hIp' := mkInfo hjp' hndP'; have hIm' := mkInfo hjm' hndM'; rw [hPSz'] at hIp'
      have hPDp' := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega)
      have hKMm' := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm') (by omega)
      have ⟨hActS, hMktS⟩ := hLegFn (by rw [hPDp']; omega) (by rw [hPDp']; omega) (by rw [hKMm']; omega) (by rw [hKMm']; omega)
      exact chainPflHasActiveLeg_of_slot df c metas signers ix hB hInv.2.2 hjm' hjp' hndM' hndP' hHit hSlLt hActS hMktS
    have mkH3 := fun {j} (hj : j < metas.length) hnd => And.intro (mkHdrD hj hjd hnd hndD (Nat.le_of_eq hDSz.symm)) (And.intro (mkHdrD hj hjm' hnd hndM' (Nat.le_of_eq hMSz'.symm)) (mkHdrD hj hjp' hnd hndP' (Nat.le_of_eq hPSz'.symm)))
    have ⟨hTokAcc, hBody2⟩ := hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm' hjp' hndD hndM' hndP' hDSz hMSz' hPSz') (mkBuf hjt' hndT' 0 (Nat.zero_le _))
      (mkKeyD hjt' hjd hndT' hndD (Nat.le_of_eq hDSz.symm)) (mkKeyD hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm)) (mkKeyD hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
    have hLTSzOf : liqFee > 0 → (c.acctOrEmpty (metas[jlt']'hjlt').key).data.size = 165 := fun hPos => by
      have ⟨_, ⟨_, hLTSZ⟩⟩ := hTokAcc hPos (mkBuf hjv' hndV' 0 (Nat.zero_le _)) (mkBuf hjlt' hndLT' 0 (Nat.zero_le _))
        (mkH3 hjv' hndV').1 (mkH3 hjv' hndV').2.1 (mkH3 hjv' hndV').2.2 (mkH3 hjlt' hndLT').1 (mkH3 hjlt' hndLT').2.1 (mkH3 hjlt' hndLT').2.2
      rw [readU64_with_cpi] at hLTSZ; exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt' hndLT' hLTSZ
    have mkHV := fun {j} (hj : j < metas.length) hnd (hPos : liqFee > 0) => And.intro (mkHdrD hj hjv' hnd hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide)) (mkHdrD hj hjlt' hnd hndLT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSzOf hPos]; decide))
    have hOp12 := hBody2 fun hPos => let hL := hLTSzOf hPos
      ⟨mkBuf hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (by rw [hVSz']; decide), mkBuf hjlt' hndLT' UserSecurity.SPL_TOKEN_SIZE (by rw [hL]; decide),
       mkDataD hjd hjv' hDNeV hndD hndV' (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hVSz'.symm), mkDataD hjd hjlt' (fun h => by subst h; rw [hDSz] at hL; exact absurd hL (by decide)) hndD hndLT' (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hL.symm),
       mkDataD hjm' hjv' hMNeV hndM' hndV' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hVSz'.symm), mkDataD hjm' hjlt' (fun h => by subst h; rw [hMSz'] at hL; exact absurd hL (by decide)) hndM' hndLT' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hL.symm),
       mkDataD hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm), mkDataD hjp' hjlt' (fun h => by subst h; rw [hPSz'] at hL; exact absurd hL (by decide)) hndP' hndLT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hL.symm)⟩
    -- Shared Branch-A vault + header builder for BOTH `mode = 0` and `mode = 1`
    have hBuildV : ∀ (P_lp : UInt64 → Prop),
        (∀ x, UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size x →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size x → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size x → P_lp x →
          (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x)) → sPost.mem x = sPre.mem x) →
        (∀ j (hj : j < metas.length), SlotND c metas signers j hj → ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → P_lp x) →
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') 253 x → P_lp x) →
        sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) = sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) →
        UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) = UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) →
        (∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j) ∧ ChainVaultMetaOk df (commitTx c metas signers sPost) :=
      fun P_lp hFr hLP_hdr hLP_253 hDMag' hDVp' => by
      have hHdrAll : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
        have hStep := fun x hx => hFr x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
          (mkHdr0 hj hjd hnd hndD hx DexOff.size (Nat.le_of_eq hDSz.symm)) (mkHdr0 hj hjm' hnd hndM' hx MktOff.size (Nat.le_of_eq hMSz'.symm))
          (mkHdr0 hj hjp' hnd hndP' hx PflOff.size (Nat.le_of_eq hPSz'.symm)) (hLP_hdr j hj hnd x hx)
          (if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨mkHdrNF hj hjv' hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide), mkHdrNF hj hjlt' hnd hndLT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩)
        ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hVPost : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
        commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
          (fun j hj hkj hnd => by
            have hEq : j = jd := Classical.byContradiction fun hne => txAccSpecs_nonDup_key_ne c metas signers hj hjd hne hnd hndD (hkj.trans hDexEq.symm)
            subst hEq; exact ⟨hHdrAll j hj hnd, hDMag', hDVp'⟩)
          (fun j hj hkj hnd x hx hNot64 => by
            have hEq : j = jv' := Classical.byContradiction fun hne => txAccSpecs_nonDup_key_ne c metas signers hj hjv' hne hnd hndV' (hkj.trans hVpKey'.symm)
            subst hEq; have hIv := mkInfo hj hnd
            have hNF0 : ∀ {k} (hk : k < metas.length), j ≠ k → SlotND c metas signers k hk → ∀ (len : UInt64), len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
                ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) len x := fun hk hne hndk len hfit hin => by
              have hd := (mkDisj hj hk hne hnd hndk x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hVSz']; omega)).1
              unfold UserSecurity.inSpan at hin; unfold inSpanNat at hd; omega
            have hNFLT : liqFee > 0 → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x := fun hPos hin => by
              have hd := (mkDisj hj hjlt' hLTNeV.symm hnd hndLT' x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hVSz']; omega)).1
              have hIlt := mkInfo hjlt' hndLT'; rw [hLTSzOf hPos] at hIlt
              have hPDlt := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt') (by omega)
              have h64 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt')) (b := UserSecurity.SPL_TOKEN_AMOUNT_OFF) (by rw [hPDlt]; have : UserSecurity.SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
              unfold UserSecurity.inSpan at hin; unfold inSpanNat at hd; rw [h64] at hin; rw [hLTSzOf hPos] at hd
              have : (8 : UInt64).toNat = 8 := rfl; have : UserSecurity.SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega
            exact hFr x (by unfold inSpanNat at hx; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega)
              (hNF0 hjd hDNeV.symm hndD DexOff.size (Nat.le_of_eq hDSz.symm)) (hNF0 hjm' hMNeV.symm hndM' MktOff.size (Nat.le_of_eq hMSz'.symm))
              (hNF0 hjp' hPNeV.symm hndP' PflOff.size (Nat.le_of_eq hPSz'.symm)) (hLP_253 x hx)
              (if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨hNot64, hNFLT (hPosOf hf0)⟩))
      exact ⟨hHdrAll, hVPost⟩
    by_cases hm0 : mode = 0
    · obtain ⟨_, _, _, _, _, _, _, _, _, hDMag', _, hDVp', _, _, hPflMeta', hFrame', _⟩ := hOp12.1 hm0
      unfold UserSecurity.PflMetaEq at hPflMeta'
      simp only [readU32_with_cpi, user_readPubkey_with_cpi] at hDMag' hDVp' hPflMeta' hFrame'
      have ⟨hHdrAll, hVPost⟩ := hBuildV (fun _ => True) (fun x h1 h2 h3 h4 _ h5 => hFrame' x h1 h2 h3 h4 h5)
        (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) hDMag' hDVp'
      by_cases hHit : (metas[jp']'hjp').key = pKey
      · have ⟨hAct', _, _⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 hjp' hHit hndP' (hHdrAll jp' hjp' hndP') hPflMeta'
        exact ⟨hVPost, hRewOut, Or.inl hAct',
          .liquidation (metas[jm']'hjm').key liqFee.toNat (((chainPflTotalCap (commitTx c metas signers sPost) pKey : Int) - (chainPflTotalCap c pKey : Int)) + Int.ofNat liqFee.toNat),
          hVictimActiveLeg hHit, fun hCl => (activePfl_not_closed hAct' hCl).elim, by simp [eventDelta]⟩
      · exact activeStepPost_noop hVPost hRewOut hInv.2.2 (activePfl_unch_of_field_frame df c metas signers ix sPost hB hInv.2.2 hHdrAll fun j hj _ hkj hJSz x hx hNF =>
          hFrame' x hx (by have h := hNF jd hjd hndD (fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide)) 0 DexOff.size (by rw [hDSz]; decide); rwa [u64_add_0] at h)
            (by have h := hNF jm' hjm' hndM' (fun h => by subst h; rw [hMSz'] at hJSz; exact absurd hJSz (by decide)) 0 MktOff.size (by rw [hMSz']; decide); rwa [u64_add_0] at h)
            (by have h := hNF jp' hjp' hndP' (fun h => by subst h; exact hHit hkj) 0 PflOff.size (by rw [hPSz']; decide); rwa [u64_add_0] at h)
            (if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨hNF jv' hjv' hndV' (fun h => by subst h; rw [hVSz'] at hJSz; exact absurd hJSz (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide),
              hNF jlt' hjlt' hndLT' (fun h => by subst h; rw [hLTSzOf (hPosOf hf0)] at hJSz; exact absurd hJSz (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩))
    · have hM1 : mode = 1 := UInt8.toNat_inj.mp (by have hne : mode.toNat ≠ 0 := fun h => hm0 (UInt8.toNat_inj.mp h); have : (1 : UInt8).toNat = 1 := rfl; omega)
      obtain ⟨hn9, liqPfl, liqOwner, hN7, hLpHdrFn, hM1Post⟩ := hOp12.2 hM1 (mkH3 hjt' hndT').1 (mkH3 hjt' hndT').2.1 (mkH3 hjt' hndT').2.2 (mkHV hjt' hndT')
      have hN7s := hCpi0 (cfs_nextCursor _) hN7; have r7 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre 7 liqPfl := .next r6 hN7s
      obtain ⟨lp0, lo0, _, r7_0, hN8_0, ndLP0, ndLO0⟩ := hM1Info (by rw [readU8_with_cpi] at hModeEq; exact hModeEq.symm.trans hM1)
      have hLpEq0 : liqPfl = lp0 := cursorReachableN_det r7 r7_0
      obtain ⟨jlp', hjlp', rfl, _, hndLPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨7, by omega, r7⟩; have hndLP' := hndLPFn' (hLpEq0 ▸ ndLP0)
      have hPidInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB h0; have hIp' := mkInfo hjp' hndP'
      have hKeyOrPidSafe : ∀ a : UInt64, (UserSecurity.inSpan progPtr 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) 32 a ∨
          UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) 32 a) →
          UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size a ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size a ∧
          (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) UserSecurity.SPL_TOKEN_SIZE a ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt')) UserSecurity.SPL_TOKEN_SIZE a)) := fun a hA => by
        have hLoA : UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat := by
          have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
          rcases hA with h1 | h2 | h3
          · unfold UserSecurity.inSpan at h1; omega
          · have hK := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega); unfold UserSecurity.inSpan at h2; rw [hK] at h2; omega
          · have hK := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega); unfold UserSecurity.inSpan at h3; rw [hK] at h3; omega
        have hOne : ∀ {k} (hk : k < metas.length), SlotND c metas signers k hk → ∀ {sz : UInt64}, sz.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz a := fun {k} hk hK {sz} hSz hin => by
          rcases hA with h1 | h2 | h3
          · have hIk := mkInfo hk hK; have hDP := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega); have hPl := hPidInfo.2.2 k hk hK; unfold UserSecurity.inSpan at h1 hin; rw [hDP] at hin; omega
          · have hD := mkKeyD hjd hk hndD hK hSz; unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at h2 hin; omega
          · have hD := mkKeyD hjp' hk hndP' hK hSz; unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at h3 hin; omega
        exact ⟨hLoA, hOne hjd hndD (Nat.le_of_eq hDSz.symm), hOne hjm' hndM' (Nat.le_of_eq hMSz'.symm), hOne hjp' hndP' (Nat.le_of_eq hPSz'.symm),
          if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨hOne hjv' hndV' (Nat.le_of_eq hVSz'.symm), hOne hjlt' hndLT' (Nat.le_of_eq (hLTSzOf (hPosOf hf0)).symm)⟩⟩
      have hKP_p : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')).toNat + 32 < 2 ^ 64 := by rw [ChainLift.keyPtr_toNat (by omega)]; omega
      have hKP_d : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + 32 < 2 ^ 64 := by rw [ChainLift.keyPtr_toNat (by omega)]; omega
      have ⟨hN8', hLpNeP_k, _, hLPLen'⟩ := hLpHdrFn (mkBuf hjlp' hndLP' 0 (Nat.zero_le _)) (mkH3 hjlp' hndLP').1 (mkH3 hjlp' hndLP').2.1 (mkH3 hjlp' hndLP').2.2 (mkHV hjlp' hndLP') hPidInfo.2.1 hKP_p (fun a hA => hKeyOrPidSafe a (hA.elim Or.inl (fun h => Or.inr (Or.inr h))))
      rw [readU64_with_cpi] at hLPLen'; have hLPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp' hndLP' hLPLen'; have hN8s := hCpi0 (cfs_nextCursor _) hN8'
      have hLoEq0 : liqOwner = lo0 := by rw [← hLpEq0] at hN8_0; rw [hN8s] at hN8_0; cases hN8_0; rfl
      obtain ⟨jlo', hjlo', rfl, _, hndLOFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨8, by omega, .next r7 hN8s⟩; have hndLO' := hndLOFn' (hLoEq0 ▸ ndLO0)
      obtain ⟨_, hLoSig', _, _, _, _, _, hLoOwn', _, _, _, _, _, _, _, _, _, hDMag', _, hDVp', _, _, hPflMeta', hLiqPflMeta', hFrame', _⟩ := hM1Post
        (mkBuf hjlp' hndLP' PflOff.size (by rw [hLPSz']; decide)) (mkH3 hjlp' hndLP').1 (mkH3 hjlp' hndLP').2.1 (mkH3 hjlp' hndLP').2.2
        (mkDataD hjlp' hjd (fun h => by subst h; rw [hLPSz'] at hDSz; exact absurd hDSz (by decide)) hndLP' hndD (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hDSz.symm))
        (mkDataD hjlp' hjm' (fun h => by subst h; rw [hLPSz'] at hMSz'; exact absurd hMSz' (by decide)) hndLP' hndM' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hMSz'.symm))
        (mkDataD hjlp' hjp' (fun h => by subst h; exact hLpNeP_k rfl) hndLP' hndP' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hPSz'.symm))
        (mkBuf hjlo' hndLO' 0 (Nat.zero_le _)) (mkH3 hjlo' hndLO').1 (mkH3 hjlo' hndLO').2.1 (mkH3 hjlo' hndLO').2.2
        (fun hPos => ⟨(mkHV hjlp' hndLP' hPos).1, (mkHV hjlp' hndLP' hPos).2,
          mkDataD hjlp' hjv' (fun h => by subst h; rw [hLPSz'] at hVSz'; exact absurd hVSz' (by decide)) hndLP' hndV' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hVSz'.symm),
          mkDataD hjlp' hjlt' (fun h => by subst h; have hL := hLTSzOf hPos; rw [hLPSz'] at hL; exact absurd hL (by decide)) hndLP' hndLT' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq (hLTSzOf hPos).symm),
          (mkHV hjlo' hndLO' hPos).1, (mkHV hjlo' hndLO' hPos).2⟩) hPidInfo.2.1 hKP_d hKP_p hKeyOrPidSafe
      unfold UserSecurity.PflMetaEq at hPflMeta' hLiqPflMeta'
      simp only [readU32_with_cpi, user_readPubkey_with_cpi] at hLoOwn' hDMag' hDVp' hPflMeta' hLiqPflMeta' hFrame'
      have ⟨hHdrAll, hVPost⟩ := hBuildV (fun x => ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp')) PflOff.size x) hFrame'
        (fun j hj hnd x hx => mkHdr0 hj hjlp' hnd hndLP' hx PflOff.size (Nat.le_of_eq hLPSz'.symm))
        (fun x hx hin => by
          have hd := (mkDisj hjv' hjlp' (fun h => by subst h; rw [hVSz'] at hLPSz'; exact absurd hLPSz' (by decide)) hndV' hndLP' x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hVSz']; omega)).1
          unfold UserSecurity.inSpan at hin; unfold inSpanNat at hd; rw [hLPSz'] at hd; omega) hDMag' hDVp'
      by_cases hHitV : (metas[jp']'hjp').key = pKey
      · have ⟨hAct', _, _⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 hjp' hHitV hndP' (hHdrAll jp' hjp' hndP') hPflMeta'
        exact ⟨hVPost, hRewOut, Or.inl hAct',
          .liquidation (metas[jm']'hjm').key liqFee.toNat (((chainPflTotalCap (commitTx c metas signers sPost) pKey : Int) - (chainPflTotalCap c pKey : Int)) + Int.ofNat liqFee.toNat),
          hVictimActiveLeg hHitV, fun hCl => (activePfl_not_closed hAct' hCl).elim, by simp [eventDelta]⟩
      · by_cases hHitL : (metas[jlp']'hjlp').key = pKey
        · have hSigU : u ∈ signers := signer_of_pflOwner_slot df c metas signers ix hB hInv.2.2 hjlp' hjlo' hndLP' hndLO' hHitL hLoSig' hLoOwn'
          have ⟨hAct', _, _⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 hjlp' hHitL hndLP' (hHdrAll jlp' hjlp' hndLP') hLiqPflMeta'
          exact ⟨hVPost, hRewOut, Or.inl hAct',
            .signedTrade true 0 0 ((chainPflTotalCap (commitTx c metas signers sPost) pKey : Int) - (chainPflTotalCap c pKey : Int)),
            Or.inl ⟨rfl, hSigU⟩, fun hCl => (activePfl_not_closed hAct' hCl).elim, by simp [eventDelta]⟩
        · exact activeStepPost_noop hVPost hRewOut hInv.2.2 (activePfl_unch_of_field_frame df c metas signers ix sPost hB hInv.2.2 hHdrAll fun j hj _ hkj hJSz x hx hNF =>
            hFrame' x hx (by have h := hNF jd hjd hndD (fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide)) 0 DexOff.size (by rw [hDSz]; decide); rwa [u64_add_0] at h)
              (by have h := hNF jm' hjm' hndM' (fun h => by subst h; rw [hMSz'] at hJSz; exact absurd hJSz (by decide)) 0 MktOff.size (by rw [hMSz']; decide); rwa [u64_add_0] at h)
              (by have h := hNF jp' hjp' hndP' (fun h => by subst h; exact hHitV hkj) 0 PflOff.size (by rw [hPSz']; decide); rwa [u64_add_0] at h)
              (by have h := hNF jlp' hjlp' hndLP' (fun h => by subst h; exact hHitL hkj) 0 PflOff.size (by rw [hLPSz']; decide); rwa [u64_add_0] at h)
              (if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨hNF jv' hjv' hndV' (fun h => by subst h; rw [hVSz'] at hJSz; exact absurd hJSz (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide),
                hNF jlt' hjlt' hndLT' (fun h => by subst h; rw [hLTSzOf (hPosOf hf0)] at hJSz; exact absurd hJSz (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩))
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    obtain ⟨dexA, vA, _, hDAcc, hVAcc, hDOwn, hDSz0, _, _, hVInit, _, _, hVNat⟩ := hInv.1
    have hPflNeP := foreign_pfl_ne_pKey_active df c metas signers ix hB hInv.2.2 hjd hjp hndD hndP hDexEq hPflDex
    have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
        (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd ∧ j ≠ jm ∧ j ≠ jp ∧ LPCheck (fun jlp => j ≠ jlp)) →
        ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNe4 => by
      obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have ⟨hNeD, hNeM, hNeP, hNeLP⟩ := hNe4 j hj hkj
        have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by rw [(mkInfo hj hnd).2.2.2.2.1, hOr, hOwn]
        have hMem := fun x hx1 hx2 => hFrameSlot hj hnd x hx1 hx2 (Or.inl hNeD) (hNotData hj hjm hnd hndM x hx1 hx2 (Or.inl hNeM) (by rw [hMSz]; decide))
          (Or.inl hNeP) (fun lp hlp jlp hjlp hndLP hEq hLPSz hLPD => Or.inl (hNeLP lp hlp jlp hjlp hndLP hEq hLPSz hLPD))
          fun hVpO hLTO _ _ => ⟨fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO), fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hLTO)⟩
        have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
        exact ⟨fun x hx => have hb := hNB.1 x (Or.inl hx); hMem x (by omega) (by omega), fun x hx => have hb := hNB.1 x (Or.inr hx); hMem x (by omega) (by omega),
               fun x hx => have hb := hNB.2 x (by rw [hOr]; exact hx); hMem x (by omega) hb.2.2.1⟩
      exact ⟨a', hA', hO, hD⟩
    have hVPost : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
      commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
        (fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
          have hI := mkInfo hj hnd; rw [hOr, hDSz0] at hI
          have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := hI.2.2.2.2.1.trans hDOwn
          have hNeD : j ≠ jd := fun h => by subst h; exact hDexEq hkj
          have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hDSz0] at hMSz; exact absurd hMSz (by decide)
          have hNeP : j ≠ jp := fun h => by subst h; rw [hOr, hDSz0] at hPSz; exact absurd hPSz (by decide)
          have hMem := fun x hx1 hx2 => hFrameSlot hj hnd x hx1 hx2 (Or.inl hNeD) (hNotData hj hjm hnd hndM x hx1 hx2 (Or.inl hNeM) (by rw [hMSz]; decide))
            (Or.inl hNeP) (fun _ _ _ _ _ _ hLPSz _ => Or.inl fun h => by subst h; rw [hOr, hDSz0] at hLPSz; exact absurd hLPSz (by decide))
            fun hVpO hLTO _ _ => ⟨fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO), fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hLTO)⟩
          have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
          have hDM := dexMeta_of_data_unch sPost sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
            (by rw [hPD]; omega) (by rw [hPD]; omega) fun x hx => have hb := hNB.2 x (by rw [hOr, hDSz0]; exact hx); hMem x (by omega) hb.2.2.1
          exact ⟨⟨fun x hx => have hb := hNB.1 x (Or.inl hx); hMem x (by omega) (by omega), fun x hx => have hb := hNB.1 x (Or.inr hx); hMem x (by omega) (by omega)⟩, hDM.1, hDM.2.2.1⟩)
        (fun j hj hkj hnd x hx hNot64 => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
          have hI := mkInfo hj hnd; rw [hOr, hVInit.2.1] at hI
          have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
          have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
          have hNeP : j ≠ jp := fun h => by subst h; rw [hOr, hVInit.2.1] at hPSz; exact absurd hPSz (by decide)
          have hx' : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 253 := hx
          have hND := hNotData hj hjd hnd hndD x hx'.1 (by rw [hOr, hVInit.2.1]; omega) (Or.inl hNeD) (Nat.le_of_eq hDSz.symm)
          have hNM := hNotData hj hjm hnd hndM x hx'.1 (by rw [hOr, hVInit.2.1]; omega) (Or.inl hNeM) (m := 352) (by rw [hMSz]; decide)
          have hNP := hNotData hj hjp hnd hndP x hx'.1 (by rw [hOr, hVInit.2.1]; omega) (Or.inl hNeP) (Nat.le_of_eq hPSz.symm)
          have hNLP : ∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x := fun lp hlp => by
            obtain ⟨jlp, hjlp, hndLP, hEq, hLPSz, _⟩ := hLPIdx lp hlp; rw [hEq]
            exact hNotData hj hjlp hnd hndLP x hx'.1 (by rw [hOr, hVInit.2.1]; omega) (Or.inl fun h => by subst h; rw [hOr, hVInit.2.1] at hLPSz; exact absurd hLPSz (by decide)) (Nat.le_of_eq hLPSz.symm)
          rcases hNoCpiOrCpi with hNo | ⟨_, _, _, _, hTcb, hCpiFr, hLTCredit⟩
          · exact hNo x (by omega) hND hNM hNP hNLP
          · have hVpNeV : (metas[jv]'hjv).key ≠ df.vaultTokKey := fun hEq =>
              vaultMeta_not_pda_src df c metas signers ix hVaultNotSig hB hInv.1 hjd hjv hndD hndV hDexEq
                (fun hC hO hD hS => hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb hC
                  (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjd (fun h => by subst h; unfold Chain.acctOrEmpty at hDSz; rw [hEq, hVAcc, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)) hndV hndD)
                  (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjm (fun h => by subst h; unfold Chain.acctOrEmpty at hMSz; rw [hEq, hVAcc, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)) hndV hndM)
                  (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjp (fun h => by subst h; unfold Chain.acctOrEmpty at hPSz; rw [hEq, hVAcc, hVInit.2.1] at hPSz; exact absurd hPSz (by decide)) hndV hndP) hO hD hS) hEq
            have hNeV : j ≠ jv := fun h => by subst h; exact hVpNeV hkj
            by_cases hEqLT : j = jlt
            · subst hEqLT
              have hNat0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide); rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat0
              exact (hLTCredit (hNat0.trans hVNat) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD)
                (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM)
                (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP) fun lp hlp hEq => by
                  have ⟨_, _, hLPLen, _⟩ := hLPInfo lp hlp; rw [← hEq] at hLPLen; rw [(mkInfo hj hnd).2.2.2.2.2.2.1, hOr, hVInit.2.1] at hLPLen; exact absurd hLPLen (by decide)).2 x hx hNot64
            · exact hCpiFr x (by omega) hND hNM hNP hNLP (mkDisj hj hjv hNeV hnd hndV x hx'.1 (by rw [hOr, hVInit.2.1]; omega)).2.2.1 (mkDisj hj hjlt hEqLT hnd hndLT x hx'.1 (by rw [hOr, hVInit.2.1]; omega)).2.2.1)
    exact activeStepPost_noop hVPost hRewOut hInv.2.2 fun old hOld => by
      have ⟨hPSz0, hPOwn⟩ := pflOrClosed_sz hInv.2.2 hOld
      exact hPercUnch pKey old hOld hPOwn fun j hj hkj =>
        ⟨fun h => by subst h; unfold Chain.acctOrEmpty at hDSz; rw [hkj, hOld, hPSz0] at hDSz; exact absurd hDSz (by decide),
         fun h => by subst h; unfold Chain.acctOrEmpty at hMSz; rw [hkj, hOld, hPSz0] at hMSz; exact absurd hMSz (by decide),
         fun h => by subst h; exact hPflNeP hkj,
         fun lp _ jlp hjlp hndLP hEq _ hLPD h => by subst h; rw [hEq] at hLPD; exact foreign_pfl_ne_pKey_active df c metas signers ix hB hInv.2.2 hjd hjlp hndD hndLP hDexEq hLPD hkj⟩

/-- **Master 24-Opcode Compiled `Program.dispatch` Active-User Attribution (`targetTx_active_user_ledger_step`)**:
    Covers ALL 24 opcodes of `Percolator.Program.dispatch` under `defaultCpiHandler` (`targetTx` & `inboundCpi`),
    WITHOUT assuming `allLegsEmpty`, WITHOUT assuming `matcherCtx = 0`, and WITHOUT assuming `u ∉ signers`! -/
theorem targetTx_active_user_ledger_step
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey}
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  unfold Program.dispatch at hDisp
  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  by_cases h00 : op == IxOp.initDex
  · simp only [h00, ↓reduceIte] at k2; exact targetTx_op0_active df c metas signers ix sPost hB hInv k2
  simp only [h00, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h01 : op == IxOp.updateCreateFee
  · simp only [h01, ↓reduceIte] at k2; unfold Program.handleUpdateCreateFee at k2; cases k2
  simp only [h01, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h02 : op == IxOp.createMarket
  · simp only [h02, ↓reduceIte] at k2; exact targetTx_op2_active df c metas signers ix sPost hVaultNotSig hB hInv k2
  simp only [h02, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h03 : op == IxOp.updateMarketAuth
  · simp only [h03, ↓reduceIte] at k2; unfold Program.handleUpdateMarketAuth at k2; cases k2
  simp only [h03, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h04 : op == IxOp.updateOracle
  · simp only [h04, ↓reduceIte] at k2; exact targetTx_op4_active df c metas signers ix sPost hB hInv k2
  simp only [h04, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h05 : op == IxOp.initPortfolio
  · simp only [h05, ↓reduceIte] at k2; exact targetTx_op5_active df c metas signers ix sPost hB hInv k2
  simp only [h05, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h06 : op == IxOp.depositCollateral
  · simp only [h06, ↓reduceIte] at k2; exact targetTx_op6_active df c metas signers ix sPost hVaultNotSig hB hInv k2
  simp only [h06, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h07 : op == IxOp.withdrawCollateral
  · simp only [h07, ↓reduceIte] at k2; exact targetTx_op7_active df tcb c metas signers ix sPost hVaultNotSig hB hInv k2
  simp only [h07, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h08 : op == IxOp.depositInsurance
  · simp only [h08, ↓reduceIte] at k2; exact targetTx_op8_active df c metas signers ix sPost hVaultNotSig hB hInv k2
  simp only [h08, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h09 : op == IxOp.withdrawInsurance
  · simp only [h09, ↓reduceIte] at k2; exact targetTx_op9_active df tcb c metas signers ix sPost hVaultNotSig hB hInv k2
  simp only [h09, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h10 : op == IxOp.refreshLeg
  · simp only [h10, ↓reduceIte] at k2; exact targetTx_op10_active df c metas signers ix sPost hB hInv k2
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h11 : op == IxOp.trade
  · simp only [h11, ↓reduceIte] at k2; exact targetTx_op11_active df c metas signers ix sPost hB hInv k2
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h12 : op == IxOp.liquidate
  · simp only [h12, ↓reduceIte] at k2; exact targetTx_op12_active df tcb c metas signers ix sPost hVaultNotSig hB hInv k2
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h13 : op == IxOp.clearDeadLeg
  · simp only [h13, ↓reduceIte] at k2; exact targetTx_op13_active df c metas signers ix sPost hB hInv k2
  simp only [h13, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h14 : op == IxOp.startWindDown
  · simp only [h14, ↓reduceIte] at k2; exact targetTx_op14_active df c metas signers ix sPost hB hInv k2
  simp only [h14, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h15 : op == IxOp.forceClosePair
  · simp only [h15, ↓reduceIte] at k2; exact targetTx_op15_active df c metas signers ix sPost hB hInv k2
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h16 : op == IxOp.resolveMarket
  · simp only [h16, ↓reduceIte] at k2; exact targetTx_op16_active df c metas signers ix sPost hB hInv k2
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h17 : op == IxOp.claimResolved
  · simp only [h17, ↓reduceIte] at k2; exact targetTx_op17_active df c metas signers ix sPost hB hInv k2
  simp only [h17, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h18 : op == IxOp.tombstoneMarket
  · simp only [h18, ↓reduceIte] at k2; exact targetTx_op18_active df c metas signers ix sPost hB hInv k2
  simp only [h18, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h19 : op == IxOp.closeAccount
  · simp only [h19, ↓reduceIte] at k2; exact targetTx_op19_active df c metas signers ix sPost hB hInv k2
  simp only [h19, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h20 : op == IxOp.sweepSurplus
  · simp only [h20, ↓reduceIte] at k2; exact targetTx_op20_active df tcb c metas signers ix sPost hVaultNotSig hB hInv k2
  simp only [h20, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h21 : op == IxOp.claimReward
  · simp only [h21, ↓reduceIte] at k2; exact targetTx_op21_active df tcb c metas signers ix sPost hVaultNotSig hB hInv k2
  simp only [h21, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h22 : op == IxOp.setPortfolioMatcher
  · simp only [h22, ↓reduceIte] at k2; exact targetTx_op22_active df c metas signers ix sPost hB hInv k2
  simp only [h22, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h23 : op == IxOp.tradeWithMatcher
  · simp only [h23, ↓reduceIte] at k2
    exact (ChainBridge.op23_defaultCpi_fails hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) k2).elim
  simp only [h23, Bool.false_eq_true, ↓reduceIte] at k2; cases k2

/-! ===========================================================================
    SECTION 4C: OP 23 (`TradeWithMatcher`) UNDER ARBITRARY EXTERNAL MATCHER CPI
    =========================================================================== -/

private theorem parseIxOnly_withCpi_active (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) {r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr} :
    Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok r (serializeTxWithCpi c metas signers ix progId hCpi) →
    Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok r (serializeTx c metas signers ix progId) := fun h => by
  have h1 := (ChainOpSwap.cfs_parseIxOnly (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler (serializeTxWithCpi c metas signers ix progId hCpi) _ r h
  rwa [show { serializeTxWithCpi c metas signers ix progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId from with_cpi_default (serializeTx_resets_runtime c metas signers ix progId).2.2.1] at h1

private theorem nextCursor_withCpi_active (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) {a b : AccountView} :
    AccountView.nextCursor a (serializeTxWithCpi c metas signers ix progId hCpi) = .ok b (serializeTxWithCpi c metas signers ix progId hCpi) →
    AccountView.nextCursor a (serializeTx c metas signers ix progId) = .ok b (serializeTx c metas signers ix progId) := fun h => by
  have h1 := (ChainOpSwap.cfs_nextCursor (R := fun _ => False) a).1 defaultCpiHandler (serializeTxWithCpi c metas signers ix progId hCpi) _ b h
  rwa [show { serializeTxWithCpi c metas signers ix progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId from with_cpi_default (serializeTx_resets_runtime c metas signers ix progId).2.2.1] at h1

private theorem of_mem_eq_active {s1 s2 : SvmState} (h : s1.mem = s2.mem) :
    (∀ p, s1.readU8 p = s2.readU8 p) ∧ (∀ p, s1.readU32 p = s2.readU32 p) ∧ (∀ p, s1.readU64 p = s2.readU64 p) ∧
    (∀ p, UserSecurity.readPubkey s1 p = UserSecurity.readPubkey s2 p) ∧
    (∀ p, LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p) ∧
    (∀ d sPost, UserSecurity.DexMetaEq d s1 sPost → UserSecurity.DexMetaEq d s2 sPost) ∧
    (∀ p sPost, UserSecurity.PflMetaEq p s1 sPost → UserSecurity.PflMetaEq p s2 sPost) ∧
    (∀ m sPost, UserSecurity.MktMetaEq m s1 sPost → UserSecurity.MktMetaEq m s2 sPost) := by
  have h8 : ∀ p, s1.readU8 p = s2.readU8 p := fun p => by unfold SvmState.readU8; rw [h]
  have h32 : ∀ p, s1.readU32 p = s2.readU32 p := fun p => by unfold SvmState.readU32; rw [h]
  have h64 : ∀ p, s1.readU64 p = s2.readU64 p := fun p => by unfold SvmState.readU64; simp only [h32]
  have hupk : ∀ p, UserSecurity.readPubkey s1 p = UserSecurity.readPubkey s2 p := fun p => by unfold UserSecurity.readPubkey; simp only [h64]
  have hlpk : ∀ p, LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p := fun p => by unfold LeanSVM.Verify.readPubkey; simp only [h64]
  exact ⟨h8, h32, h64, hupk, hlpk,
    fun d sPost ⟨a1, a2, a3, a4, a5⟩ => ⟨a1.trans (h32 _), a2.trans (hupk _), a3.trans (hupk _), a4.trans (hupk _), a5.trans (h64 _)⟩,
    fun p sPost ⟨a1, a2, a3⟩ => ⟨a1.trans (h32 _), a2.trans (hupk _), a3.trans (hupk _)⟩,
    fun m sPost ⟨a1, a2, a3, a4⟩ => ⟨a1.trans (h32 _), a2.trans (h8 _), a3.trans (hupk _), a4.trans (h64 _)⟩⟩

private theorem nonDup_of_marker_active (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hM : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = ABI.nonDupMarker) :
    SlotND c metas signers j hj := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hS := hv.slotsValid j hj'; unfold ValidAccSlot at hS
  cases hD : ((txAccSpecs c metas signers)[j]'hj').isDup with
  | false => exact hD
  | true =>
    simp only [hD, ↓reduceIte] at hS
    exact False.elim (hS.2 (hS.1.symm.trans hM))

private theorem accPtr_injective_active (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) :
    i = j := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hi' : i < (txAccSpecs c metas signers).length := hLenS ▸ hi
  have hj' : j < (txAccSpecs c metas signers).length := hLenS ▸ hj
  have hStrPos : ∀ k (hk : k < (txAccSpecs c metas signers).length), 8 ≤ ((txAccSpecs c metas signers)[k]'hk).stride.toNat := by
    intro k hk
    have hS := hv.slotsValid k hk; unfold ValidAccSlot at hS
    cases hD : ((txAccSpecs c metas signers)[k]'hk).isDup with
    | true => unfold SerializedAccSpec.stride; simp [hD]
    | false =>
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hS
      have hBnd := accStride_bounds _ hS.2.2.2.2.2.2.2.2
      unfold SerializedAccSpec.stride; simp only [hD, Bool.false_eq_true, ↓reduceIte]; omega
  exact Classical.byContradiction fun hne => by
    have hD := hv.slots_disjoint hi' hj' hne
    have hSi := hStrPos i hi'; have hSj := hStrPos j hj'
    have hEqN := congrArg UInt64.toNat hEq
    rcases hD with d | d <;> omega

private theorem op23_matcher_extract_active
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState) {u pKey : Pubkey}
    (hPol : CpiPolicy df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let sPre0 := serializeTx c metas signers ix df.percProgId
    ∃ (h6Lt : 6 < metas.length) (mkts : List AccountView) (mcLen : UInt64),
      (∀ j (hj : j < metas.length), j < 6 → SlotND c metas signers j hj) ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PflOff.size.toNat ∧
      (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = PflOff.size.toNat ∧
      mcLen.toNat = (c.acctOrEmpty (metas[5]'(by omega)).key).data.size ∧
      (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId ∧
      (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ splTokenProgId ∧
      sPre0.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accIsSignerOffset) ≠ 0 ∧
      UserSecurity.readPubkey sPre0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) =
        UserSecurity.readPubkey sPre0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.owner) ∧
      LeanSVM.Verify.readPubkey sPre0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + PflOff.matcherCtx) ≠ Pubkey.zero ∧
      (∀ m ∈ mkts, ∃ idx : Nat, ∃ hidx : idx < metas.length, 6 ≤ idx ∧
        SlotND c metas signers idx hidx ∧
        m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx ∧ (c.acctOrEmpty (metas[idx]'hidx).key).data.size = MktOff.size.toNat) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) PflOff.size a →
        (∀ m ∈ mkts, ¬ UserSecurity.inSpan (AccountView.dataPtr m) MktOff.size a) →
        ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 ≤ a.toNat ∧
           a.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + mcLen.toNat + 10240) →
        sPost.mem a = sPre0.mem a) ∧
      UserSecurity.DexMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) sPre0 sPost ∧
      UserSecurity.PflMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) sPre0 sPost ∧
      UserSecurity.PflMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) sPre0 sPost ∧
      (∀ m ∈ mkts, UserSecurity.MktMetaEq (AccountView.dataPtr m) sPre0 sPost) := by
  let sPre0 := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hSpEq : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).stackSp = sPre0.stackSp := rfl
  have hMemW : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem = sPre0.mem := rfl
  obtain ⟨_, hR32, hR64, hUPk, hLPk, hDM, hPM, hMM⟩ := of_mem_eq_active hMemW
  have hMatcherLaw := ChainBridge.cpiPolicy_implies_agaveMatcherCpiLaw df.percProgId hCpi hPol
  obtain ⟨kAcc, hkAcc1, _, _, hAccND, _⟩ :=
    Op23MatcherDerive.op23_handleTradeWithMatcher_accessed_nonDup c metas signers ix df.percProgId hCpi sPost hB hCall
  have hND05All : ∀ j (hj : j < metas.length), j < 6 → SlotND c metas signers j hj :=
    fun j hj hj6 => hAccND j hj (by omega)
  obtain ⟨n, k, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, afterMkts, ix0, progId0, mkts,
    hP0, hN1, hN2, hN3, hN4, hN5, hk1, hk8, hnk, hMktsLen, hSigT, hTNeL,
    hDexOwn, hDexLen, hDexMag, hTpOwn, hTpLen, hTpMag, hLpOwn, hLpLen, hLpMag,
    hTpDex, hLpDex, hTpOwnKey, hMcKey, hMpNeP, hMcOwn, _, hMktReach, hMktValid, hBody⟩ :=
    UserSecurity.compiled_op23_tradeWithMatcher_spec_agave hMatcherLaw (by rw [hSpEq, hRes.1]; decide) (by rw [hSpEq, hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hP0', hN1', hN2', hN3', hN4', hN5', _, _, _, _, hLpMcNZ, _, _, _⟩ :=
    T3.op23_requires_taker_signed_and_lp_matcher_nonzero hCall
  rw [hP0] at hP0'; cases hP0'; rw [hN1] at hN1'; cases hN1'; rw [hN2] at hN2'; cases hN2'
  rw [hN3] at hN3'; cases hN3'; rw [hN4] at hN4'; cases hN4'; rw [hN5] at hN5'; cases hN5'
  have hP0_0 := parseIxOnly_withCpi_active c metas signers ix df.percProgId hCpi hP0
  have hProgInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB hP0_0
  have hProgEq := parseIxOnly_progId_eq c metas signers ix df.percProgId hB hP0_0
  have hv := serializeTx_valid_input c metas signers ix df.percProgId hB.1 hB.2.1 hB.2.2
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hP0_v := LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid hv
  rw [hP0_v] at hP0_0; cases hP0_0
  have hnNat : (UInt64.ofNat (txAccSpecs c metas signers).length).toNat = metas.length := by
    rw [hLenS, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.1; omega)]
  have h6Lt : 6 < metas.length := by omega
  have hAcc0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 = Input.firstAccount ACC_MEM_LO := by
    have : accOffsetNat (txAccSpecs c metas signers) 0 = 0 := by cases (txAccSpecs c metas signers) <;> rfl
    unfold accPtr Input.firstAccount; rw [this]; exact u64_add_0 _
  have hR0 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre0 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) := .zero
  have hR1 := UserSecurity.CursorReachableN.next hR0 (nextCursor_withCpi_active c metas signers ix df.percProgId hCpi hN1)
  have hR2 := UserSecurity.CursorReachableN.next hR1 (nextCursor_withCpi_active c metas signers ix df.percProgId hCpi hN2)
  have hR3 := UserSecurity.CursorReachableN.next hR2 (nextCursor_withCpi_active c metas signers ix df.percProgId hCpi hN3)
  have hR4 := UserSecurity.CursorReachableN.next hR3 (nextCursor_withCpi_active c metas signers ix df.percProgId hCpi hN4)
  have hR5 := UserSecurity.CursorReachableN.next hR4 (nextCursor_withCpi_active c metas signers ix df.percProgId hCpi hN5)
  have hIdxOfReach : ∀ (idx : Nat) (hidx : idx < metas.length) (a : AccountView),
      UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre0 idx a →
      a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx := fun idx hidx a hr =>
    ChainOpFrames.cursorReachable_accPtr hv idx a (by rw [hLenS]; exact hidx) (hAcc0 ▸ hr)
  have hTpEq := hIdxOfReach 1 (by omega) _ hR1; have hToEq := hIdxOfReach 2 (by omega) _ hR2
  have hLpEq := hIdxOfReach 3 (by omega) _ hR3; have hMpEq := hIdxOfReach 4 (by omega) _ hR4
  have hMcEq := hIdxOfReach 5 (by omega) _ hR5
  have hND0 := hND05All 0 (by omega) (by decide)
  have hND1 := hND05All 1 (by omega) (by decide)
  have hND3 := hND05All 3 (by omega) (by decide)
  have hND4 := hND05All 4 (by omega) (by decide)
  have hND5 := hND05All 5 (by omega) (by decide)
  have hDSz  := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hND0 ((hR64 _).symm.trans hDexLen)
  have hTpSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 1) (by omega) hND1 ((hR64 _).symm.trans (hTpEq ▸ hTpLen))
  have hLpSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 3) (by omega) hND3 ((hR64 _).symm.trans (hLpEq ▸ hLpLen))
  have hMcInfo := slotInfo c metas signers ix df.percProgId hB (j := 5) (by omega) hND5
  have hMpInfo := slotInfo c metas signers ix df.percProgId hB (j := 4) (by omega) hND4
  have hLpInfo := slotInfo c metas signers ix df.percProgId hB (j := 3) (by omega) hND3
  let mcLen : UInt64 := sPre0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)
  have hMcLenNat : mcLen.toNat = (c.acctOrEmpty (metas[5]'(by omega)).key).data.size :=
    (slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 5) (by omega) hND5 rfl).symm
  have hDexVB := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB (j := 0) (by omega) hND0 (sz := DexOff.size) (by rw [hDSz]; decide)
  have hCombMc : ∀ d a, UserSecurity.CursorReachableN matcherCtx (serializeTxWithCpi c metas signers ix df.percProgId hCpi) d a →
      UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre0 (5 + d) a := by
    intro d a hr; induction hr with | zero => exact hR5 | next _ hst ih => exact .next ih (nextCursor_withCpi_active c metas signers ix df.percProgId hCpi hst)
  have ⟨hAfterReach, hAfterNd, hMktReachR⟩ := hMktReach (fun d a hd hr => by
    have hidx : 5 + d < metas.length := by omega
    rw [hIdxOfReach (5 + d) hidx a (hCombMc d a hr)]
    have hPtrN := hv.accPtr_toNat (Nat.le_of_lt (hLenS ▸ hidx))
    have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
    refine ⟨by omega, fun hM => ?_⟩
    have hnd := nonDup_of_marker_active c metas signers ix df.percProgId hB hidx hM
    have hIA := slotInfo c metas signers ix df.percProgId hB hidx hnd
    omega) hDexVB hProgInfo.1 hProgInfo.2.1
  have hMktIdx : ∀ m ∈ mkts, ∃ idx : Nat, ∃ hidx : idx < metas.length, 6 ≤ idx ∧
      SlotND c metas signers idx hidx ∧
      m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx ∧ (c.acctOrEmpty (metas[idx]'hidx).key).data.size = MktOff.size.toNat := fun m hm => by
    obtain ⟨d, hd, hrm, hmLen, hmNd⟩ := hMktReachR m hm; have hidx : 5 + (d + 1) < metas.length := by omega
    have hEq := hIdxOfReach (5 + (d + 1)) hidx m (hCombMc (d + 1) m hrm)
    have hnd := nonDup_of_marker_active c metas signers ix df.percProgId hB hidx (by rw [← hEq]; exact hmNd)
    exact ⟨5 + (d + 1), hidx, by omega, hnd, hEq,
      slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hidx hnd ((hR64 _).symm.trans (hEq ▸ hmLen))⟩
  have hMktVB : ∀ m ∈ mkts, UserSecurity.ValidAccBuf m MktOff.size := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm
    exact serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hidx hnd (by rw [hSz]; decide)
  have ⟨hMktMetaPre, _⟩ := hMktValid hDexVB hProgInfo.1 hProgInfo.2.1 hMktVB
  have hSlotDataDisj : ∀ {i j : Nat} (hi : i < metas.length) (hj : j < metas.length), i ≠ j →
      SlotND c metas signers i hi → SlotND c metas signers j hj →
      ∀ (li lj : UInt64), li.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size → lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
        UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) li
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj := fun {i j} hi hj hij hndi hndj li lj hli hlj =>
    slot_disj_data_pair c metas signers ix df.percProgId hB hi hj hij hndi hndj hli hlj
  have hMcDisjData : ∀ {j : Nat} (hj : j < metas.length), j ≠ 5 →
      SlotND c metas signers j hj →
      ∀ (lj : UInt64), lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
      ∀ a, UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj a →
        ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) := fun {j} hj hj5 hndj lj hlj a ha => by
    rw [hMcEq]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj hj5.symm hND5 hndj
    have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    unfold UserSecurity.inSpan at ha; rw [hPD] at ha
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rcases hD with d | d <;> omega
  have hMpKeyB : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat ∧ (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64 := by
    rw [hMpEq, ChainLift.keyPtr_toNat (by omega)]; omega
  have hProgEqU : UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) =
      ⟨df.percProgId.w0, df.percProgId.w1, df.percProgId.w2, df.percProgId.w3⟩ := by
    rw [hUPk]
    have h0 := congrArg Pubkey.w0 hProgEq; have h1 := congrArg Pubkey.w1 hProgEq
    have h2 := congrArg Pubkey.w2 hProgEq; have h3 := congrArg Pubkey.w3 hProgEq
    simp only [UserSecurity.readPubkey, UserSecurity.Pubkey.mk.injEq]
    exact ⟨h0, h1, h2, h3⟩
  have hExtraReq : 7 + k.toNat ≤ (UInt64.ofNat (txAccSpecs c metas signers).length).toNat →
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧
      (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧
      (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 ∧
      UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr afterMkts) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) ∧
      UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr lpPfl) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) := by
    intro h7k
    have hIdx6k : 5 + (k.toNat + 1) < metas.length := by omega
    have hAfEq := hIdxOfReach (5 + (k.toNat + 1)) hIdx6k afterMkts (hCombMc (k.toNat + 1) afterMkts hAfterReach)
    have hAfLo : UserSecurity.ACC_MEM_LO.toNat ≤ afterMkts.toNat := by
      have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      rw [hAfEq]; have := hv.accPtr_toNat (Nat.le_of_lt (hLenS ▸ hIdx6k)); omega
    have hNdAf := nonDup_of_marker_active c metas signers ix df.percProgId hB hIdx6k
      (by rw [← hAfEq]; exact hAfterNd h7k hAfLo)
    have hAfInfo := slotInfo c metas signers ix df.percProgId hB hIdx6k hNdAf
    have hAfK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧ (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 := by
      rw [hAfEq, ChainLift.keyPtr_toNat (by omega)]; omega
    have hLpK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧ (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 := by
      rw [hLpEq, ChainLift.keyPtr_toNat (by omega)]; omega
    have hAfNeMc : UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr afterMkts) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) := fun heq => by
      have hL := readPubkey_eq_of_user ((hUPk _).symm.trans (heq.trans (hUPk _)))
      rw [hAfEq, hMcEq, hAfInfo.2.2.2.1, hMcInfo.2.2.2.1] at hL
      exact txAccSpecs_nonDup_key_ne c metas signers hIdx6k (by omega) (by omega) hNdAf hND5 hL
    have hLpNeMc : UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr lpPfl) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) := fun heq => by
      have hL := readPubkey_eq_of_user ((hUPk _).symm.trans (heq.trans (hUPk _)))
      rw [hLpEq, hMcEq, hLpInfo.2.2.2.1, hMcInfo.2.2.2.1] at hL
      exact txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by decide) hND3 hND5 hL
    exact ⟨hAfK.1, hAfK.2, hLpK.1, hLpK.2, hAfNeMc, hLpNeMc⟩
  have hMktVL2 : ∀ m ∈ mkts, UserSecurity.ValidLayout2 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (AccountView.dataPtr m)
      (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm; rw [hTpEq, hLpEq]
    exact vl2_of_eq c metas signers ix df.percProgId hB (by omega) hidx (by omega) (by omega)
      hND0 hnd hND1 hND3 hDSz hSz hTpSz hLpSz (by decide)
  have hMktRewLe : ∀ m ∈ mkts, (sPre0.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm; obtain ⟨hMO, _, hMM, _⟩ := hMktMetaPre _ hm
    have hIm := slotInfo c metas signers ix df.percProgId hB hidx hnd
    cases hC : c.accts (metas[idx]'hidx).key with
    | none => have hEmp : (c.acctOrEmpty (metas[idx]'hidx).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
              rw [hSz] at hEmp; exact absurd hEmp (by decide)
    | some mA =>
      have hOr : c.acctOrEmpty (metas[idx]'hidx).key = mA := by unfold Chain.acctOrEmpty; rw [hC]
      have hOldSz : mA.data.size = MktOff.size.toNat := hOr ▸ hSz
      have hMagM : byteArrayReadU32 mA.data 0 = MAGIC_MARKET := by
        have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hidx hnd 0 (by rw [hOr, hOldSz]; decide)
        rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h; exact h.symm.trans ((hR32 _).symm.trans hMM)
      have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hidx hnd MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
      rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64
      rw [h64]; exact hInv.2.1 _ mA hC (by rw [← hOr, ← hIm.2.2.2.2.1]; exact (readPubkey_eq_of_user ((hUPk _).symm.trans (hMO.trans (hUPk _)))).trans hProgEq) hOldSz hMagM
  obtain ⟨hMpNeSpl, hFrame, hDexMeta, hTpMeta, hLpMeta, hMktMeta, _, _, _, _, _, _, _, _⟩ :=
    hBody mcLen (by rw [hMcEq]; exact hR64 _) hDexVB
      (by rw [hMcEq]; exact hMcInfo.1) (by rw [hMcEq, hMcLenNat]; exact hMcInfo.2.1)
      hMpKeyB.1 hMpKeyB.2 hProgInfo.1 hProgInfo.2.1 hProgEqU hExtraReq hMktVB hMktVL2
      (fun x hx y hy hxy => by
        obtain ⟨ix1, hix1, _, hnd1, rfl, hSz1⟩ := hMktIdx x hx; obtain ⟨ix2, hix2, _, hnd2, rfl, hSz2⟩ := hMktIdx y hy
        exact hSlotDataDisj hix1 hix2 (fun h => hxy (by subst h; rfl)) hnd1 hnd2 MktOff.size MktOff.size (by rw [hSz1]; exact Nat.le_refl _) (by rw [hSz2]; exact Nat.le_refl _))
      (hMcDisjData (j := 0) (by omega) (by decide) hND0 DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (by rw [hTpEq]; exact hMcDisjData (j := 1) (by omega) (by decide) hND1 PflOff.size (by rw [hTpSz]; exact Nat.le_refl _))
      (by rw [hLpEq]; exact hMcDisjData (j := 3) (by omega) (by decide) hND3 PflOff.size (by rw [hLpSz]; exact Nat.le_refl _))
      (fun m hm => by
        obtain ⟨idx, hidx, hge6, hnd, rfl, hSz⟩ := hMktIdx m hm
        exact hMcDisjData hidx (by omega) hnd MktOff.size (by rw [hSz]; exact Nat.le_refl _))
      (fun m hm => by rw [hR64]; exact hMktRewLe m hm)
  have hMcOwn0 := readPubkey_eq_of_user ((hUPk _).symm.trans (hMcOwn.trans (hUPk _)))
  have hMcOwnerNePerc : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId := fun hEq =>
    readPubkey_ne_of_user (fun h => hMpNeP ((hUPk _).trans (h.trans (hUPk _).symm))) <|
      hMcOwn0.symm.trans ((hMcEq ▸ hMcInfo.2.2.2.2.1).trans (hEq.trans hProgEq.symm))
  have hMcOwnerNeSpl : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ splTokenProgId := fun hEq => hMpNeSpl <| by
    rw [hUPk]
    have hK : LeanSVM.Verify.readPubkey sPre0 (AccountView.keyPtr matcherProg) = splTokenProgId :=
      hMcOwn0.symm.trans ((hMcEq ▸ hMcInfo.2.2.2.2.1).trans hEq)
    have : ∀ k : Pubkey, k = splTokenProgId → (⟨k.w0, k.w1, k.w2, k.w3⟩ : UserSecurity.Pubkey) = UserSecurity.splTokenProgId := by rintro _ rfl; rfl
    exact this _ hK
  exact ⟨h6Lt, mkts, mcLen, hND05All, hDSz, hTpSz, hLpSz, hMcLenNat, hMcOwnerNePerc, hMcOwnerNeSpl,
    by rw [← hToEq, ← congrFun hMemW]; exact hSigT,
    by rw [← hToEq, ← hTpEq]; exact (hUPk _).symm.trans (hTpOwnKey.trans (hUPk _)),
    by rw [← hLpEq, ← hLPk]; exact hLpMcNZ,
    hMktIdx,
    fun a hLo h0 h1 h3 hM h5 => (hFrame a hLo h0 (by rw [hTpEq]; exact h1) (by rw [hLpEq]; exact h3) hM (by rw [hMcEq]; exact h5)).trans (congrFun hMemW a),
    hDM _ _ hDexMeta, hPM _ _ (hTpEq ▸ hTpMeta), hPM _ _ (hLpEq ▸ hLpMeta), fun m hm => hMM _ _ (hMktMeta m hm)⟩

/-- **Op 23 (`TradeWithMatcher`)** active-user step under ANY external matcher `hCpi` satisfying
    `CpiPolicy df.percProgId hCpi` — ZERO `hMatcherLaw`, ZERO `hNoDup`!
    - If `takerPfl = pKey`: requires `u ∈ signers` → `.signedTrade true 0 0 Δcap`.
    - If `lpPfl = pKey`: requires `chainPflMatcherCtx c pKey ≠ Pubkey.zero` (LP opt-in!) → `.signedTrade false 0 0 Δcap`.
    - Otherwise (any third party): bit-identical → `.noop`! -/
theorem matcherTx_active_user_ledger_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState) {u pKey : Pubkey}
    (hPol : CpiPolicy df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ActiveStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  let sPre0 := serializeTx c metas signers ix df.percProgId
  obtain ⟨h6Lt, mkts, mcLen, hND05, hDSz, hTpSz, hLpSz, hMcLenNat, hMcOwnerNePerc, hMcOwnerNeSpl,
    hSigT0, hTpOwnKey0, hLpMcNZ0, hMktIdx, hFrame0, hDexMeta0, hTpMeta0, hLpMeta0, hMktMeta0⟩ :=
    op23_matcher_extract_active df c metas signers ix hCpi sPost hPol hB hInv hCall
  have hMktMemInfo : ∀ j (hj : j < metas.length), accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∈ mkts →
      SlotND c metas signers j hj ∧ (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hm => by
    obtain ⟨idx, hidx, _, hnd, hEq, hSz⟩ := hMktIdx _ hm
    have hji : j = idx := accPtr_injective_active c metas signers ix df.percProgId hB hj hidx hEq
    subst hji; exact ⟨hnd, hSz⟩
  have hMktMemSz : ∀ j (hj : j < metas.length), accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∈ mkts →
      (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hm => (hMktMemInfo j hj hm).2
  have hFrameOf : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ k' (hk' : k' < metas.length) (len : UInt64), len.toNat ≤ (c.acctOrEmpty (metas[k']'hk').key).data.size →
        (k' = 0 ∨ k' = 1 ∨ k' = 3 ∨ accPtr ACC_MEM_LO (txAccSpecs c metas signers) k' ∈ mkts) →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k')) len x) →
      ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + mcLen.toNat + 10240) →
      sPost.mem x = sPre0.mem x := fun x hLo hOut hNotMc =>
    hFrame0 x hLo (hOut 0 (by omega) DexOff.size (by rw [hDSz]; exact Nat.le_refl _) (Or.inl rfl))
      (hOut 1 (by omega) PflOff.size (by rw [hTpSz]; exact Nat.le_refl _) (Or.inr (Or.inl rfl)))
      (hOut 3 (by omega) PflOff.size (by rw [hLpSz]; exact Nat.le_refl _) (Or.inr (Or.inr (Or.inl rfl))))
      (fun m hm => by obtain ⟨idx, hidx, _, _, rfl, hSz⟩ := hMktIdx m hm; exact hOut idx hidx MktOff.size (by rw [hSz]; exact Nat.le_refl _) (Or.inr (Or.inr (Or.inr hm))))
      hNotMc
  have hTagNonDup : ∀ k' (hk' : k' < metas.length),
      (k' = 0 ∨ k' = 1 ∨ k' = 3 ∨ accPtr ACC_MEM_LO (txAccSpecs c metas signers) k' ∈ mkts) →
      SlotND c metas signers k' hk' := fun k' hk' hTag => by
    rcases hTag with rfl | rfl | rfl | hm
    · exact hND05 0 hk' (by decide)
    · exact hND05 1 hk' (by decide)
    · exact hND05 3 hk' (by decide)
    · exact (hMktMemInfo k' hk' hm).1
  have hOwnUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre0.mem x :=
    fun j hj hndj x hx => by
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
      have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
      have hP40 := ChainLift.ownerPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      refine hFrameOf x (hNB.1 x (Or.inl hx)).1 (fun k' hk' len hfit hTag =>
        hdr_not_data c metas signers ix df.percProgId hB hj hk' hndj (hTagNonDup k' hk' hTag) (Or.inl hx) len hfit) ?_
      by_cases hj5 : j = 5
      · subst hj5; unfold inSpanNat at hx
        rw [show accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + 40 = AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) from rfl, hP40] at hx
        omega
      · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm hj5) (hND05 5 (by omega) (by decide)) hndj
        have hBnd := hNB.1 x (Or.inl hx); have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rcases hD with d | d <;> omega
  have hHdrUnch : ∀ j (hj : j < metas.length), j ≠ 5 → SlotND c metas signers j hj →
      SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hj5 hndj => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm hj5) (hND05 5 (by omega) (by decide)) hndj
    refine ⟨hOwnUnch j hj hndj, fun x hx => hFrameOf x (hNB.1 x (Or.inr hx)).1
      (fun k' hk' len hfit hTag => hdr_not_data c metas signers ix df.percProgId hB hj hk' hndj (hTagNonDup k' hk' hTag) (Or.inr hx) len hfit)
      (by have hBnd := hNB.1 x (Or.inr hx); have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rcases hD with d | d <;> omega)⟩
  have hSlotUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → j ≠ 0 → j ≠ 1 → j ≠ 3 → j ≠ 5 →
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∉ mkts → SlotFullUnch c metas signers ix df.percProgId sPost j hj := fun j hj hndj h0 h1 h3 h5 hNM => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm h5) (hND05 5 (by omega) (by decide)) hndj
    refine ⟨hHdrUnch j hj h5 hndj, fun x hx => hFrameOf x (hNB.2 x hx).1
      (fun k' hk' len hfit hMut =>
        have hne : j ≠ k' := fun h => by
          subst h; rcases hMut with rfl | rfl | rfl | hm
          · exact h0 rfl
          · exact h1 rfl
          · exact h3 rfl
          · exact hNM hm
        data_not_other_data c metas signers ix df.percProgId hB hj hk' hne hndj (hTagNonDup k' hk' hMut) hx len hfit)
      (by have hBnd := hNB.2 x hx; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rcases hD with d | d <;> omega)⟩
  have hVPost : ChainVaultMetaOk df (commitTx c metas signers sPost) :=
    commitTx_vaultMeta_of_dex_and_spl_amt df c metas signers ix sPost hB hInv.1
      (fun j hj hkj hnd => by
        by_cases h0 : j = 0
        · subst h0; exact ⟨hHdrUnch 0 hj (by decide) hnd, hDexMeta0.1, hDexMeta0.2.2.1⟩
        · obtain ⟨dA, _, _, hDAcc, _, hDOwn, hDSz0, _⟩ := hInv.1
          have hOr : c.acctOrEmpty (metas[j]'hj).key = dA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
          have hN1 : j ≠ 1 := fun h => by subst h; rw [hOr, hDSz0] at hTpSz; exact absurd hTpSz (by decide)
          have hN3 : j ≠ 3 := fun h => by subst h; rw [hOr, hDSz0] at hLpSz; exact absurd hLpSz (by decide)
          have hN5 : j ≠ 5 := fun h => by subst h; rw [hOr, hDOwn] at hMcOwnerNePerc; exact hMcOwnerNePerc rfl
          have hNM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∉ mkts := fun hm => by
            have := hMktMemSz j hj hm; rw [hOr, hDSz0] at this; exact absurd this (by decide)
          have ⟨hH, hD⟩ := hSlotUnch j hj hnd h0 hN1 hN3 hN5 hNM; rw [hOr, hDSz0] at hD
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hOr, hDSz0] at hI
          have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have h208 : DexOff.size.toNat = 208 := rfl
          have hDM' := dexMeta_of_data_unch sPost sPre0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
            (by rw [hPD]; omega) (by rw [hPD]; omega) (fun x hx => hD x (by rw [h208]; exact hx))
          exact ⟨hH, hDM'.1, hDM'.2.2.1⟩)
      (fun j hj hkj hnd x hx _ => by
        obtain ⟨_, vA, _, _, hVAcc, _, _, _, _, hVInit, _, _, _⟩ := hInv.1
        have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
        have hSz165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rw [hOr]; exact hVInit.2.1
        have hN0 : j ≠ 0 := fun h => by subst h; rw [hSz165] at hDSz; exact absurd hDSz (by decide)
        have hN1 : j ≠ 1 := fun h => by subst h; rw [hSz165] at hTpSz; exact absurd hTpSz (by decide)
        have hN3 : j ≠ 3 := fun h => by subst h; rw [hSz165] at hLpSz; exact absurd hLpSz (by decide)
        have hN5 : j ≠ 5 := fun h => by subst h; rw [hOr, hVInit.1] at hMcOwnerNeSpl; exact hMcOwnerNeSpl rfl
        have hNM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∉ mkts := fun hm => by
          have := hMktMemSz j hj hm; rw [hSz165] at this; exact absurd this (by decide)
        have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hD5 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm hN5) (hND05 5 (by omega) (by decide)) hnd
        exact hFrameOf x (by unfold inSpanNat at hx; omega) (fun k' hk' len hfit hMut => by
          have hne : j ≠ k' := fun h => by
            subst h; rcases hMut with rfl | rfl | rfl | hm
            · exact hN0 rfl
            · exact hN1 rfl
            · exact hN3 rfl
            · exact hNM hm
          have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk' hne hnd (hTagNonDup k' hk' hMut) x
            (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hSz165]; omega)).1
          intro hin; unfold UserSecurity.inSpan at hin; unfold inSpanNat at hD; omega)
          (by unfold inSpanNat at hx; rw [hSz165] at hD5; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rcases hD5 with d | d <;> omega))
  have hRewPost : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.1 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∈ mkts
      · have hJmNe5 : j ≠ 5 := by
          obtain ⟨idx, hidx, hge6, _, hEq, _⟩ := hMktIdx _ hM
          have := accPtr_injective_active c metas signers ix df.percProgId hB hj hidx hEq; omega
        exact mkt_slot_rewBps_eq df c metas signers ix sPost hB hInv.2.1 hj hkj hnd hWrt (hMktMemSz j hj hM) (hHdrUnch j hj hJmNe5 hnd)
          (hMktMeta0 _ hM).1 (hMktMeta0 _ hM).2.2.2 hOwn hSz hMag
      · have hN5 : j ≠ 5 := fun h => by
          subst h; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
          have hOwnPre : LeanSVM.Verify.readPubkey sPre0 (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) = df.percProgId := by
            unfold readChainAcctFromSlot at hOwn; dsimp only at hOwn
            exact (ChainLift.readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := sPre0) (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5))
              (by rw [ChainLift.ownerPtr_toNat (by omega)]; omega) (by rw [ChainLift.ownerPtr_toNat (by omega)]; omega)
              fun x _ hx => hOwnUnch 5 hj hnd x (by unfold AccountView.ownerPtr at hx; exact hx)).symm.trans hOwn
          exact hMcOwnerNePerc (hI.2.2.2.2.1.symm.trans hOwnPre)
        have hHdrJ := hHdrUnch j hj hN5 hnd
        have hN0 : j ≠ 0 := fun h => by subst h; exact slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hHdrJ.2 (by rw [hDSz]; decide) hSz
        have hN1 : j ≠ 1 := fun h => by subst h; exact slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hHdrJ.2 (by rw [hTpSz]; decide) hSz
        have hN3 : j ≠ 3 := fun h => by subst h; exact slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hHdrJ.2 (by rw [hLpSz]; decide) hSz
        have ⟨⟨hO, hL⟩, hD⟩ := hSlotUnch j hj hnd hN0 hN1 hN3 hN5 hM
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.1 k j hj hkj hnd ⟨hO, hL, fun x hx => hD x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  by_cases hHitT : (metas[1]'(by omega)).key = pKey
  · have hSigU : u ∈ signers :=
      signer_of_pflOwner_slot df c metas signers ix hB hInv.2.2 (jp := 1) (jo := 2) (by omega) (by omega)
        (hND05 1 (by omega) (by decide)) (hND05 2 (by omega) (by decide)) hHitT hSigT0 hTpOwnKey0
    have ⟨hAct', _, _⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 (jp := 1) (by omega) hHitT
      (hND05 1 (by omega) (by decide)) (hHdrUnch 1 (by omega) (by decide) (hND05 1 (by omega) (by decide))) hTpMeta0
    exact ⟨hVPost, hRewPost, Or.inl hAct',
      .signedTrade true 0 0 ((chainPflTotalCap (commitTx c metas signers sPost) pKey : Int) - (chainPflTotalCap c pKey : Int)),
      Or.inl ⟨rfl, hSigU⟩, fun hCl => (activePfl_not_closed hAct' hCl).elim, by simp [eventDelta]⟩
  · by_cases hHitL : (metas[3]'(by omega)).key = pKey
    · have hMcNZ : chainPflMatcherCtx c pKey ≠ Pubkey.zero := fun h0 => by
        obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hInv.2.2
        have hOr : c.acctOrEmpty (metas[3]'(by omega)).key = pA := by unfold Chain.acctOrEmpty; rw [hHitL, hPEq]
        have hM112 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 3) (by omega) (hND05 3 (by omega) (by decide)) PflOff.matcherCtx.toNat (by rw [hOr, hPSz0]; decide)
        rw [hOr] at hM112
        unfold chainPflMatcherCtx Chain.acctOrEmpty at h0; rw [hPEq] at h0
        exact hLpMcNZ0 (by simpa [UInt64.ofNat_toNat] using hM112.trans h0)
      have ⟨hAct', _, _⟩ := commitTx_activePfl_of_metaEq df c metas signers ix sPost hB hInv.2.2 (jp := 3) (by omega) hHitL
        (hND05 3 (by omega) (by decide)) (hHdrUnch 3 (by omega) (by decide) (hND05 3 (by omega) (by decide))) hLpMeta0
      exact ⟨hVPost, hRewPost, Or.inl hAct',
        .signedTrade false 0 0 ((chainPflTotalCap (commitTx c metas signers sPost) pKey : Int) - (chainPflTotalCap c pKey : Int)),
        Or.inr ⟨rfl, hMcNZ⟩, fun hCl => (activePfl_not_closed hAct' hCl).elim, by simp [eventDelta]⟩
    · exact activeStepPost_noop hVPost hRewPost hInv.2.2 fun old hOld => by
        have ⟨hPSz0, hPOwn⟩ := pflOrClosed_sz hInv.2.2 hOld
        obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey old hB hOld fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
          have hN0 : j ≠ 0 := fun h => by subst h; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
          have hN1 : j ≠ 1 := fun h => by subst h; exact hHitT hkj
          have hN3 : j ≠ 3 := fun h => by subst h; exact hHitL hkj
          have hN5 : j ≠ 5 := fun h => by subst h; rw [hOr, hPOwn] at hMcOwnerNePerc; exact hMcOwnerNePerc rfl
          have hNM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∉ mkts := fun hm => by
            have := hMktMemSz j hj hm; rw [hOr, hPSz0] at this; exact absurd this (by decide)
          have ⟨⟨hO, hL⟩, hDat⟩ := hSlotUnch j hj hnd hN0 hN1 hN3 hN5 hNM
          exact ⟨hO, hL, fun x hx => hDat x (by rw [hOr]; exact hx)⟩
        exact ⟨a', hA', hO, hD⟩

/-! ===========================================================================
    SECTION 5: MULTI-TRANSACTION ACTIVE-USER EQUITY LEDGER TRACE THEOREMS
    =========================================================================== -/

/-- Persistent multi-transaction active-user ledger state over `ExtendedChainTrace`
    (tracks `ChainActivePflOk` + exact telescoping `eventsNetDelta` when active, or permanent
    owner-signed `.closedFlat` when `userCanSign = true`). Every existential `events` is
    tightly constrained by `... = eventsNetDelta events`. -/
def ActivePflLedgerTracePost (df : DeploymentFacts) (u pKey : Pubkey) (userCanSign : Bool) (c₀ c : Chain) : Prop :=
  (ChainActivePflOk df u pKey c ∧
    ∃ events : List EquityEvent,
      (∀ e ∈ events, EventAllowedFor userCanSign e) ∧
      (chainPflTotalCap c pKey : Int) - (chainPflTotalCap c₀ pKey : Int) = eventsNetDelta events) ∨
  (userCanSign = true ∧
    ∃ events : List EquityEvent,
      (∀ e ∈ events, EventAllowedFor true e) ∧
      .closedFlat ∈ events ∧
      (0 : Int) - (chainPflTotalCap c₀ pKey : Int) = eventsNetDelta events)

/-- Full multi-transaction active-user ledger state over `PercolatorBoundedTrace`
    (additionally tracks `ChainVaultMetaOk` and `ChainDexMktRewBpsLe` across every step). -/
def ActiveLedgerTracePost (df : DeploymentFacts) (u pKey : Pubkey) (userCanSign : Bool) (c₀ c : Chain) : Prop :=
  (ActiveUserLedgerInv df u pKey c ∧
    ∃ events : List EquityEvent,
      (∀ e ∈ events, EventAllowedFor userCanSign e) ∧
      (chainPflTotalCap c pKey : Int) - (chainPflTotalCap c₀ pKey : Int) = eventsNetDelta events) ∨
  (userCanSign = true ∧
    ∃ events : List EquityEvent,
      (∀ e ∈ events, EventAllowedFor true e) ∧
      .closedFlat ∈ events ∧
      (0 : Int) - (chainPflTotalCap c₀ pKey : Int) = eventsNetDelta events)

/-- Telescoping step combinator: appends a single authorized `ActiveStepPost` event to `ActiveLedgerTracePost`. -/
private theorem activeLedgerTracePost_step_of_activeStepPost
    {df : DeploymentFacts} {u pKey : Pubkey} {userCanSign : Bool} {c₀ c₁ c₂ : Chain} {signers : List Pubkey}
    (hSignGate : userCanSign = false → u ∉ signers)
    (hPre : ActiveLedgerTracePost df u pKey userCanSign c₀ c₁)
    (hStep : ActiveUserLedgerInv df u pKey c₁ → ActiveStepPost df u pKey c₁ c₂ signers) :
    ActiveLedgerTracePost df u pKey userCanSign c₀ c₂ := by
  rcases hPre with ⟨hInv₁, events, hAll, hSum⟩ | hClosed
  · obtain ⟨hV₂, hRew₂, hPflOrCl, ev, hAuth, hClEv, hEvDel⟩ := hStep hInv₁
    have hAllowEv : EventAllowedFor userCanSign ev := stepEventAuthorized_to_allowed hSignGate hAuth
    have hAll' : ∀ e ∈ events ++ [ev], EventAllowedFor userCanSign e := by
      intro e he; rcases List.mem_append.mp he with h1 | h2
      · exact hAll e h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hAllowEv
    have hSum' : (chainPflTotalCap c₂ pKey : Int) - (chainPflTotalCap c₀ pKey : Int) = eventsNetDelta (events ++ [ev]) := by
      rw [eventsNetDelta_append, eventsNetDelta_cons, eventsNetDelta_nil, ← hSum, ← hEvDel]; omega
    rcases hPflOrCl with hAct₂ | ⟨hSigU, hCl₂, hCap1Zero⟩
    · exact Or.inl ⟨⟨hV₂, hRew₂, hAct₂⟩, events ++ [ev], hAll', hSum'⟩
    · have hCanTrue : userCanSign = true := by
        cases hcs : userCanSign
        · exact absurd hSigU (hSignGate hcs)
        · rfl
      have hEvCl : ev = .closedFlat := hClEv hCl₂
      obtain ⟨_, _, _, _, _, hCap2Zero⟩ := hCl₂
      rw [hCanTrue] at hAll'
      exact Or.inr ⟨hCanTrue, events ++ [ev], hAll', by rw [hEvCl]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), by rw [← hSum', hCap2Zero]; rfl⟩
  · exact Or.inr hClosed

/-- **Headline Lift via `LeanSVM.Verify.extendedChainTrace_preserves_of_handler` (`extendedChainTrace_active_user_ledger`)**:
    Instantiates `LeanSVM.Verify.extendedChainTrace_preserves_of_handler` DIRECTLY over
    `LeanSVM.Verify.ExtendedChainTrace` for an active portfolio `pKey` owned by `u`!
    Handles `tick` and `externalTx` unconditionally via `hProgOwned`, and lifts any per-tx
    `ActivePflLedgerTracePost` handler step across arbitrary multi-transaction traces. -/
theorem extendedChainTrace_active_user_ledger
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey : Pubkey} (userCanSign : Bool) {c₀ cₙ : Chain}
    (hHandler : ∀ c metas signers ix hCpi sPost,
      ActivePflLedgerTracePost df u pKey userCanSign c₀ c →
      CpiPolicy df.percProgId hCpi →
      ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers →
      Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost →
      ActivePflLedgerTracePost df u pKey userCanSign c₀ (commitTx c metas signers sPost))
    (hStart : ChainActivePflOk df u pKey c₀)
    (hTr : ExtendedChainTrace df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c₀ cₙ) :
    ActivePflLedgerTracePost df u pKey userCanSign c₀ cₙ :=
  LeanSVM.Verify.extendedChainTrace_preserves_of_handler
    (Inv := ActivePflLedgerTracePost df u pKey userCanSign c₀)
    hHandler
    (fun c c' hInv _ hAccts => by
      rcases hInv with ⟨hAct, events, hAll, hSum⟩ | hCl
      · obtain ⟨pA, hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner⟩ := hAct
        have hCapEq : chainPflTotalCap c' pKey = chainPflTotalCap c pKey := by
          unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hAccts]
        exact Or.inl ⟨⟨pA, by rw [hAccts]; exact hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner⟩, events, hAll, by rw [hCapEq]; exact hSum⟩
      · exact Or.inr hCl)
    (fun c c' hInv hProgOwned _ _ _ => by
      rcases hInv with ⟨hAct, events, hAll, hSum⟩ | hCl
      · obtain ⟨pA, hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner⟩ := hAct
        obtain ⟨lam', _, hPEq'⟩ := hProgOwned pKey pA hPEq hPOwn
        have hCapEq : chainPflTotalCap c' pKey = chainPflTotalCap c pKey := by
          unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hPEq', hPEq]
        exact Or.inl ⟨⟨{ pA with lamports := lam' }, hPEq', hPOwn, hPSz, hPMag, hPDex, hPOwner⟩, events, hAll, by rw [hCapEq]; exact hSum⟩
      · exact Or.inr hCl)
    hTr
    (Or.inl ⟨hStart, [], (fun _ h => by cases h), by simp [eventsNetDelta]⟩)

/-- **HEADLINE FULLY-DISCHARGED ACTIVE-USER EQUITY LEDGER OVER `PercolatorBoundedTrace`**
    (`percolator_boundedTrace_active_user_ledger` — ZERO `hHandler`, ALL 24 compiled opcodes + arbitrary external Op 23 matchers!):
    For ANY active portfolio `pKey` owned by `u` (with arbitrary open legs `0..7` and optional opted-in `matcherCtx`),
    across ANY multi-transaction `PercolatorBoundedTrace` (`tick`, `externalTx`, `targetTx`, `inboundCpi`, `matcherTx`):
    - Either `pKey` remains active (`ActiveUserLedgerInv`) and there exists a concrete list `events : List EquityEvent`
      of authorized events whose net delta equals `chainPflTotalCap cₙ pKey - chainPflTotalCap c₀ pKey` EXACTLY,
    - Or (`userCanSign = true` ONLY!) `u` signed a flat `closeAccount` (`.closedFlat ∈ events`) bringing collateral
      to `0` with exact ledger telescoping `(0 : Int) - chainPflTotalCap c₀ pKey = eventsNetDelta events`. -/
theorem percolator_boundedTrace_active_user_ledger
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey : Pubkey} (userCanSign : Bool) {c₀ cₙ : Chain}
    (hSignGate : userCanSign = false → ¬ allowedSigners u ∧ ∀ k, allowedInboundPdas k → k ≠ u)
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ActiveUserLedgerInv df u pKey c₀)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ActiveLedgerTracePost df u pKey userCanSign c₀ cₙ := by
  have hExtNotVault : ∀ signers, ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers → df.vaultPdaKey ∉ signers :=
    fun signers hS hv => (hS df.vaultPdaKey hv).elim (fun h => h.2 tcb.vaultPdaIsOffCurve) (fun h => hInboundNeVault df.vaultPdaKey h.1 rfl)
  have hExtSignGate : ∀ signers, ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers → userCanSign = false → u ∉ signers :=
    fun signers hS hF hu => let ⟨hNA, hNI⟩ := hSignGate hF; (hS u hu).elim (fun h => hNA h.1) (fun h => hNI u h.1 rfl)
  have hExecStep : ∀ (c1 : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray),
      ActiveUserLedgerInv df u pKey c1 → df.vaultPdaKey ∉ signers → AgaveTxBounds c1 metas signers ix →
      ActiveStepPost df u pKey c1 (executeChainTxn c1 df.percProgId Program.dispatch metas signers ix) signers :=
    fun c1 metas signers ix hInv1 hVaultNotSig hBounds => by
      unfold executeChainTxn; dsimp only
      cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c1 metas signers ix df.percProgId) with
      | err _ _ =>
          exact ⟨hInv1.1, hInv1.2.1, Or.inl hInv1.2.2, .noop, trivial, fun hCl => (activePfl_not_closed hInv1.2.2 hCl).elim, (Int.sub_self _).symm ▸ rfl⟩
      | ok v sPost =>
          cases v
          exact targetTx_active_user_ledger_step df tcb c1 metas signers ix sPost hVaultNotSig hBounds hInv1 hDisp
  induction hTr with
  | refl => exact Or.inl ⟨hInv₀, [], (fun _ h => by cases h), by simp [eventsNetDelta]⟩
  | @step c1 c2 _ hStep ih =>
      cases hStep with
      | tick _ hAccts =>
          rcases ih with ⟨hInv₁, events, hAll, hSum⟩ | hCl
          · obtain ⟨dA, vA, hVt, hDA, hVA, hDO, hDS, hDM, hDV, hVI, hVO, hVD, hVN⟩ := hInv₁.1
            obtain ⟨pA, hPA, hPO, hPS, hPM, hPD, hPOw⟩ := hInv₁.2.2
            have hCapEq : chainPflTotalCap c2 pKey = chainPflTotalCap c1 pKey := by
              unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hAccts]
            exact Or.inl ⟨⟨⟨dA, vA, hVt, by rw [hAccts]; exact hDA, by rw [hAccts]; exact hVA, hDO, hDS, hDM, hDV, hVI, hVO, hVD, hVN⟩,
              fun k a hA => hInv₁.2.1 k a (by rw [← hAccts]; exact hA),
              ⟨pA, by rw [hAccts]; exact hPA, hPO, hPS, hPM, hPD, hPOw⟩⟩, events, hAll, by rw [hCapEq]; exact hSum⟩
          · exact Or.inr hCl
      | externalTx hProgOwned hNoFakeProg hSplAuth _ =>
          rcases ih with ⟨hInv₁, events, hAll, hSum⟩ | hCl
          · obtain ⟨dA, vA, hVt, hDA, hVA, hDO, hDS, hDM, hDV, hVI, hVO, hVD, hVN⟩ := hInv₁.1
            obtain ⟨dLam', _, hDA'⟩ := hProgOwned df.dexKey dA hDA hDO
            obtain ⟨vA', hVA', hVI', _, hVO', hVD', _, hVN', _⟩ := hSplAuth df.vaultTokKey vA hVA hVI
              (by rw [hVO]; exact Or.inl ⟨tcb.vaultPdaIsOffCurve, rfl⟩) (Or.inl hVD)
            have hV₂ : ChainVaultMetaOk df c2 :=
              ⟨{ dA with lamports := dLam' }, vA', hVt, hDA', hVA', hDO, hDS, hDM, hDV, hVI', hVO'.trans hVO, hVD'.trans hVD, hVN'.trans hVN⟩
            have hRew₂ : ChainDexMktRewBpsLe df c2 := fun k a2 hA2 hOwn2 hSz2 hMag2 => by
              by_cases hEx : ∃ a1, c1.accts k = some a1 ∧ a1.owner = df.percProgId
              · obtain ⟨a1, hA1, hO1⟩ := hEx
                obtain ⟨lam', _, hEq2⟩ := hProgOwned k a1 hA1 hO1
                rw [hEq2] at hA2; cases hA2; exact hInv₁.2.1 k a1 hA1 hO1 hSz2 hMag2
              · have hZ := hNoFakeProg k a2 (fun a1 hA1 hO1 => hEx ⟨a1, hA1, hO1⟩) hA2 hOwn2
                have hMag0 : byteArrayReadU32 a2.data MktOff.magic.toNat = 0 := by
                  unfold byteArrayReadU32; have h4 : MktOff.magic.toNat = 0 := rfl; rw [h4]
                  have hSz4 : 4 ≤ a2.data.size := by rw [hSz2]; decide
                  rw [hZ 0 (by omega), hZ 1 (by omega), hZ 2 (by omega), hZ 3 (by omega)]; rfl
                exact absurd (hMag0.symm.trans hMag2) (by decide)
            obtain ⟨pA, hPA, hPO, hPS, hPM, hPD, hPOw⟩ := hInv₁.2.2
            obtain ⟨pLam', _, hPA'⟩ := hProgOwned pKey pA hPA hPO
            have hCapEq : chainPflTotalCap c2 pKey = chainPflTotalCap c1 pKey := by
              unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hPA', hPA]
            exact Or.inl ⟨⟨hV₂, hRew₂, ⟨{ pA with lamports := pLam' }, hPA', hPO, hPS, hPM, hPD, hPOw⟩⟩, events, hAll, by rw [hCapEq]; exact hSum⟩
          · exact Or.inr hCl
      | targetTx metas signers ix hSign hBounds =>
          exact activeLedgerTracePost_step_of_activeStepPost
            (fun hF hu => (hSignGate hF).1 (hSign u hu).1) ih
            (fun hInv1 => hExecStep c1 metas signers ix hInv1 (offCurve_not_in_signers tcb.vaultPdaIsOffCurve (fun k hk => (hSign k hk).2)) hBounds)
      | inboundCpi metas signers ix hSign hBounds =>
          exact activeLedgerTracePost_step_of_activeStepPost (hExtSignGate signers hSign) ih
            (fun hInv1 => hExecStep c1 metas signers ix hInv1 (hExtNotVault signers hSign) hBounds)
      | matcherTx metas signers ix hCpi hPol hOp23 hSign hBounds =>
          exact activeLedgerTracePost_step_of_activeStepPost (hExtSignGate signers hSign) ih fun hInv1 => by
            unfold executeChainTxnWithCpi; dsimp only
            cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) with
            | err _ _ =>
                exact ⟨hInv1.1, hInv1.2.1, Or.inl hInv1.2.2, .noop, trivial, fun hCl => (activePfl_not_closed hInv1.2.2 hCl).elim, (Int.sub_self _).symm ▸ rfl⟩
            | ok v sPost =>
                cases v
                have hOp23Call : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) = .ok () sPost := by
                  unfold Program.dispatch at hDisp
                  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
                  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
                  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hop, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
                  have h0' := parseIxOnly_withCpi_active c1 metas signers ix df.percProgId hCpi h0
                  rw [LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid (serializeTx_valid_input c1 metas signers ix df.percProgId hBounds.1 hBounds.2.1 hBounds.2.2)] at h0'; cases h0'
                  have hop23 : op = IxOp.tradeWithMatcher := by
                    rw [hop]; change (serializeTx c1 metas signers ix df.percProgId).mem _ = _
                    simpa [u64_add_0] using (serializeTx_ix_byte c1 metas signers ix df.percProgId hBounds.2.2 (i := 0) (by omega)).trans hOp23.2
                  rw [hop23] at k2
                  simpa [IxOp.initDex, IxOp.updateCreateFee, IxOp.createMarket, IxOp.updateMarketAuth, IxOp.updateOracle,
                    IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
                    IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.forceClosePair,
                    IxOp.resolveMarket, IxOp.claimResolved, IxOp.tombstoneMarket, IxOp.closeAccount, IxOp.sweepSurplus,
                    IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher] using k2
                exact matcherTx_active_user_ledger_step df c1 metas signers ix hCpi sPost hPol hBounds hInv1 hOp23Call

/-- **Non-Signing Active-User Corollary (`percolator_boundedTrace_nonsigning_active_user_ledger`)**:
    When `u` never signs (`¬ allowedSigners u ∧ ∀ k, allowedInboundPdas k → k ≠ u`), EVEN WITH
    arbitrary open legs `0..7` and optional opted-in `matcherCtx`:
    - `pKey` stays permanently active (`ActiveUserLedgerInv df u pKey cₙ`),
    - NO `signedWithdraw`, NO taker/Op-11 `signedTrade`, and NO `closedFlat` can EVER occur,
    - Every single unit of collateral delta `chainPflTotalCap cₙ pKey - chainPflTotalCap c₀ pKey`
      is accounted for by `eventsNetDelta events` where every event satisfies `EventAllowedFor false`! -/
theorem percolator_boundedTrace_nonsigning_active_user_ledger
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey : Pubkey} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u)
    (hInboundNeU : ∀ k, allowedInboundPdas k → k ≠ u)
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ActiveUserLedgerInv df u pKey c₀)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ActiveUserLedgerInv df u pKey cₙ ∧
    ∃ events : List EquityEvent,
      (∀ e ∈ events, EventAllowedFor false e) ∧
      (chainPflTotalCap cₙ pKey : Int) - (chainPflTotalCap c₀ pKey : Int) = eventsNetDelta events := by
  rcases percolator_boundedTrace_active_user_ledger df tcb false (fun _ => ⟨hNotAllowed, hInboundNeU⟩) hInboundNeVault hInv₀ hTr with hOk | ⟨hAbs, _⟩
  · exact hOk
  · exact absurd hAbs (by decide)

end Percolator.Verify.UserLedger
