/-
  Percolator.ChainBuckets — V2.2 port helper (M2 StakeMath / M5 NftMath bridges), re-based onto
  upstream percolator-lean 74d0e1ba.

  Upstream 87290e9e routes 100% of trade fees to `F` (`creditTradeFee`: `C -= fee`, `F += fee`; the
  `rewardBps` field, `Spec.ChainDexMktRewBpsLe` and `ChainStepSummary.rewBpsLePres` are gone), so
  `ChainStepSummary.dexConservedPres : ChainDexConserved c1 → ChainDexConserved c2` needs no side
  condition and `Promises.ChainGlobalInv` has three conjuncts (dex conservation, receipt bounds,
  per-market S1(a)). Market accounts are 360 bytes; the dex is still 128 bytes, same offsets.

  Upstream 74d0e1ba deleted `Verify.ChainCommit`, `Verify.ChainBridge` and `Verify.InsReceiptSum`
  and moved to a 128-byte `Dex` with FOUR buckets (`C + I + R + F = V`; the S bucket
  `totalSurplus` is gone, dust now lands in `I` or `F`). The core invariant is now
  `Percolator.Verify.Spec.ChainDexConserved df c` (4-bucket `C + I + R + F = V ≤ vault.splAmount`
  plus dex / vault binding), part of `Promises.ChainGlobalInv df c`, which is preserved over every
  `Promises.PercolatorAgaveTrace` step by `Promises.PercolatorAgaveTrace.preserves_globalInv`
  (dispatch obligation discharged by `HandlerFrames.dispatch_chainStepSummary`).

  Upstream 1ec11db (ba9b7d8 InsuranceModule extraction): the core `InsReceipt` account, `InsOff`,
  `MAGIC_INSURANCE`, `Spec.isLiveInsAcct` and the receipt clause `ChainAllReceiptsBounded` are gone
  (insurance LP shares live in the external `InsuranceModule` PDA program); `Market` is 400 bytes
  (+ `insuranceAuth` @368). `ChainGlobalInv` = `ChainDexConserved` ∧ per-market
  (S1(a) no-bankruptcy/ADL ∧ ADL pro-rata ∧ `ChainMktMaxFrontValid`). Here: `wChain_noLiveIns`
  removed (its predicate no longer exists); the strictness witness `wChainR` is now a live market with
  `maxFrontBps > BPS_DEN` instead of an orphan receipt (names `wRcpt*` kept so downstream references
  are unchanged; the headline statements are unchanged).

  Upstream a29033cb (Refactor #3 PotMutex): per-market conjunct list gains `Spec.ChainMktPotMutex`
  (`realizedPool = 0 ∨ insFronted = 0` on every live market). `wChain_globalInv` re-proved with the
  extra vacuous conjunct; `wChainR_not_globalInv` destructures 4 conjuncts. No statement changed.

  This module gives TOTAL byte readers (`Chain.acctOrEmpty`) of the REAL compiled core bytes:
    * `chainDex{C,I,R,F,V} df c` — the u64 bucket fields of the dex account at `df.dexKey`
      (same `DexOff` offsets as upstream's `acctDexTotal*` readers),
    * `chainSplVaultBalance df c` — the SPL Token v1 `amount` (byte 64) of the vault token account
      at `df.vaultTokKey`.
  `chainDexConserved_readers` turns `Spec.ChainDexConserved df c` into the two bucket facts on these
  readers. `chainDexConserved_trace_dexOnly` lifts `ChainDexConserved` alone along any
  `PercolatorAgaveTrace` (side condition: upstream `InboundPdasAvoidVault`);
  `chainDexConserved_readers_trace` (the `ChainGlobalInv` start form) is derived from it.

  NON-VACUITY: `wChain` is a concrete `Chain` holding a 128-byte dex account at the REAL mainnet
  `MAINNET_DEX` key and an initialized SPL Token v1 USDC vault at the REAL `MAINNET_VAULT_PDA`, for
  `df = MainnetFacts.mainnetDeploymentFacts`; `wChain_globalInv` proves the full upstream
  `ChainGlobalInv` on it with non-trivial buckets C=100, I=50, R=30, F=20, V=200, T=250.

  STRICTLY PURE KERNEL: `[propext, Classical.choice, Quot.sound]` only. No sorry, no axiom,
  no native_decide, no bv_decide, no maxHeartbeats.
-/
import Percolator.Verify.HandlerFrames
import Percolator.Verify.MainnetFacts

namespace Percolator.ChainBuckets

open LeanSVM.Verify
open Percolator
open Percolator.Verify

/-! ### Total byte readers on `Chain` (four buckets + actual SPL vault balance) -/

def chainDexV (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.vaultBalance.toNat).toNat
def chainDexC (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.totalCapital.toNat).toNat
def chainDexI (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.totalInsurance.toNat).toNat
def chainDexR (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.totalResidual.toNat).toNat
def chainDexF (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.totalRewards.toNat).toNat

/-- Real SPL Token v1 vault balance (`amount` u64 at byte 64 of the account at `df.vaultTokKey`). -/
def chainSplVaultBalance (df : DeploymentFacts) (c : Chain) : Nat :=
  (c.acctOrEmpty df.vaultTokKey).splAmount.toNat

theorem acctOrEmpty_of_some {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty; rw [h]

/-- The upstream 4-bucket core invariant `Spec.ChainDexConserved` gives Toly's conservation form on
    the total readers: `C + I + R + F = V` and `V ≤ T_actual`. -/
theorem chainDexConserved_readers {df : DeploymentFacts} {c : Chain}
    (h : Spec.ChainDexConserved df c) :
    chainDexC df c + chainDexI df c + chainDexR df c + chainDexF df c = chainDexV df c ∧
    chainDexV df c ≤ chainSplVaultBalance df c := by
  obtain ⟨hTok, dAcct, vAcct, hDex, _, _, _, hStock, hVault, _, _, _, _, hBacked⟩ := h
  unfold chainDexC chainDexI chainDexR chainDexF chainDexV chainSplVaultBalance
  rw [acctOrEmpty_of_some hDex, acctOrEmpty_of_some hVault]
  exact ⟨hStock, hBacked⟩


/-! ### Non-vacuity witness on the real mainnet dex / vault / USDC keys -/

/-- Little-endian byte `k` (0..7) of a u64. -/
def leByte (x : UInt64) (k : Nat) : UInt8 := (x >>> (8 * k).toUInt64).toUInt8

/-- Byte `j` (0..31) of a pubkey laid out as 4 little-endian u64 words. -/
def pkByte (p : Pubkey) (j : Nat) : UInt8 :=
  if j < 8 then leByte p.w0 j
  else if j < 16 then leByte p.w1 (j - 8)
  else if j < 24 then leByte p.w2 (j - 16)
  else leByte p.w3 (j - 24)

/-- 128-byte dex: magic, quote mint (USDC), vault PDA and the five u64 value fields
    (V=200, C=100, I=50, R=30, F=20); all other bytes 0. -/
def wDexByte (i : Nat) : UInt8 :=
  if i < 4 then leByte MAGIC_DEX.toUInt64 i
  else if 8 ≤ i ∧ i < 40 then pkByte MainnetFacts.MAINNET_USDC_MINT (i - 8)
  else if 40 ≤ i ∧ i < 72 then pkByte MainnetFacts.MAINNET_VAULT_PDA (i - 40)
  else if 88 ≤ i ∧ i < 96 then leByte 200 (i - 88)     -- V
  else if 96 ≤ i ∧ i < 104 then leByte 100 (i - 96)    -- C
  else if 104 ≤ i ∧ i < 112 then leByte 50 (i - 104)   -- I
  else if 112 ≤ i ∧ i < 120 then leByte 30 (i - 112)   -- R
  else if 120 ≤ i ∧ i < 128 then leByte 20 (i - 120)   -- F
  else 0

/-- SPL Token v1 vault bytes: mint = USDC, owner = vault PDA, amount = 250, no delegate,
    state 1 (initialized), not native. -/
def wVaultByte (i : Nat) : UInt8 :=
  if i < 32 then pkByte MainnetFacts.MAINNET_USDC_MINT i
  else if 32 ≤ i ∧ i < 64 then pkByte MainnetFacts.MAINNET_VAULT_PDA (i - 32)
  else if 64 ≤ i ∧ i < 72 then leByte 250 (i - 64)
  else if i = 108 then 1
  else 0

def wDexData : ByteArray := ByteArray.mk (Array.ofFn (n := 128) fun i => wDexByte i.val)
def wVaultData : ByteArray := ByteArray.mk (Array.ofFn (n := 165) fun i => wVaultByte i.val)

def wDexAcct : ChainAcct :=
  { key := MainnetFacts.MAINNET_DEX, owner := MainnetFacts.MAINNET_PERCOLATOR_PROG,
    lamports := 1_000_000, data := wDexData }
def wVaultAcct : ChainAcct :=
  { key := MainnetFacts.MAINNET_VAULT_PDA, owner := LeanSVM.Verify.splTokenProgId,
    lamports := 1_000_000, data := wVaultData }

def wChain : Chain where
  accts := fun k =>
    if k = MainnetFacts.MAINNET_DEX then some wDexAcct
    else if k = MainnetFacts.MAINNET_VAULT_PDA then some wVaultAcct
    else none
  keysConsistent := by
    intro k a h
    have hne : MainnetFacts.MAINNET_VAULT_PDA ≠ MainnetFacts.MAINNET_DEX := by decide
    by_cases h1 : k = MainnetFacts.MAINNET_DEX
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · by_cases h2 : k = MainnetFacts.MAINNET_VAULT_PDA
      · subst h2; simp only [hne, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
      · simp only [h1, h2, ↓reduceIte] at h; cases h

theorem wChain_dex : wChain.accts MainnetFacts.MAINNET_DEX = some wDexAcct := by
  simp only [wChain, ↓reduceIte]

theorem wChain_vault : wChain.accts MainnetFacts.MAINNET_VAULT_PDA = some wVaultAcct := by
  have hne : MainnetFacts.MAINNET_VAULT_PDA ≠ MainnetFacts.MAINNET_DEX := by decide
  simp only [wChain, hne, ↓reduceIte]

/-- Every account on `wChain` is the dex or the vault. -/
theorem wChain_accts {k : Pubkey} {a : ChainAcct} (h : wChain.accts k = some a) :
    a = wDexAcct ∨ a = wVaultAcct := by
  by_cases h1 : k = MainnetFacts.MAINNET_DEX
  · subst h1; rw [wChain_dex] at h; exact Or.inl (Option.some.inj h).symm
  · by_cases h2 : k = MainnetFacts.MAINNET_VAULT_PDA
    · subst h2; rw [wChain_vault] at h; exact Or.inr (Option.some.inj h).symm
    · simp only [wChain, h1, h2, ↓reduceIte] at h; cases h

theorem byteArrayRead_mk_ofFn (n : Nat) (f : Fin n → UInt8) (i : Nat) (hi : i < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) i = f ⟨i, hi⟩ := by
  unfold byteArrayRead
  have hsz : (ByteArray.mk (Array.ofFn f)).size = n := Array.size_ofFn
  simp only [hsz, hi, ↓reduceDIte]
  change (Array.ofFn f)[i]'(by rw [Array.size_ofFn]; exact hi) = f ⟨i, hi⟩
  exact Array.getElem_ofFn (h := by rw [Array.size_ofFn]; exact hi)

theorem wDex_read (i : Nat) (hi : i < 128) : byteArrayRead wDexData i = wDexByte i :=
  byteArrayRead_mk_ofFn 128 (fun j => wDexByte j.val) i hi

theorem wVault_read (i : Nat) (hi : i < 165) : byteArrayRead wVaultData i = wVaultByte i :=
  byteArrayRead_mk_ofFn 165 (fun j => wVaultByte j.val) i hi

theorem wDexData_size : wDexData.size = 128 := Array.size_ofFn
theorem wVaultData_size : wVaultData.size = 165 := Array.size_ofFn

/-- No account on `wChain` is a live `Market` (sizes 128 / 165 ≠ 400 = `MktOff.size`). -/
theorem wChain_noLiveMkt {k : Pubkey} {a : ChainAcct} (h : wChain.accts k = some a) (p : Pubkey) :
    ¬ Spec.isLiveMktAcct p a := by
  rintro ⟨_, hSz, _⟩
  rcases wChain_accts h with rfl | rfl
  · rw [show wDexAcct.data.size = 128 from wDexData_size] at hSz; exact absurd hSz (by decide)
  · rw [show wVaultAcct.data.size = 165 from wVaultData_size] at hSz; exact absurd hSz (by decide)

/-- **Non-vacuity**: the 4-bucket `ChainDexConserved` holds on `wChain` for the REAL mainnet
    deployment facts. Byte reads are closed by kernel evaluation (`decide +kernel`). -/
theorem wChain_dexConserved :
    Spec.ChainDexConserved MainnetFacts.mainnetDeploymentFacts wChain := by
  refine ⟨rfl, wDexAcct, wVaultAcct, wChain_dex, ⟨rfl, wDexData_size, ?_⟩, ?_, ?_, ?_,
    wChain_vault, ⟨rfl, wVaultData_size, ?_⟩, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **Non-vacuity of the trace start hypothesis**: the full upstream `ChainGlobalInv` holds on
    `wChain` (the per-market S1(a) / ADL pro-rata / fronting-cap clauses hold because `wChain` has no
    live market). 1ec11db: receipt clause gone (insurance LP shares moved to `InsuranceModule`).
    a29033c: `ChainGlobalInv` gained a 4th per-market conjunct `ChainMktPotMutex`
    (`realizedPool = 0 ∨ insFronted = 0`); also vacuous here (no live market). Statement unchanged. -/
theorem wChain_globalInv :
    Promises.ChainGlobalInv MainnetFacts.mainnetDeploymentFacts wChain := by
  refine ⟨wChain_dexConserved, ?_⟩
  intro m a h
  exact ⟨fun hLive => absurd hLive (wChain_noLiveMkt h _),
         fun hLive => absurd hLive (wChain_noLiveMkt h _),
         fun hLive => absurd hLive (wChain_noLiveMkt h _),
         fun hLive => absurd hLive (wChain_noLiveMkt h _)⟩

/-- The readers on the witness: C=100, I=50, R=30, F=20, V=200, T=250 (all non-zero, V < T). -/
theorem wChain_readers :
    chainDexC MainnetFacts.mainnetDeploymentFacts wChain = 100 ∧
    chainDexI MainnetFacts.mainnetDeploymentFacts wChain = 50 ∧
    chainDexR MainnetFacts.mainnetDeploymentFacts wChain = 30 ∧
    chainDexF MainnetFacts.mainnetDeploymentFacts wChain = 20 ∧
    chainDexV MainnetFacts.mainnetDeploymentFacts wChain = 200 ∧
    chainSplVaultBalance MainnetFacts.mainnetDeploymentFacts wChain = 250 := by
  have hD : wChain.acctOrEmpty MainnetFacts.mainnetDeploymentFacts.dexKey = wDexAcct :=
    acctOrEmpty_of_some wChain_dex
  have hV : wChain.acctOrEmpty MainnetFacts.mainnetDeploymentFacts.vaultTokKey = wVaultAcct :=
    acctOrEmpty_of_some wChain_vault
  unfold chainDexC chainDexI chainDexR chainDexF chainDexV chainSplVaultBalance
    ChainAcct.splAmount
  rw [hD, hV]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Non-vacuity of the trace side condition on the real mainnet inbound-PDA set. -/
theorem mainnet_inboundAvoidVault :
    Promises.InboundPdasAvoidVault MainnetFacts.mainnetDeploymentFacts
      MainnetFacts.mainnetAllowedInboundPdas :=
  MainnetFacts.mainnetAllowedInboundPdas_ne_vault


/-! ### Dex-only trace preservation (start needs only `ChainDexConserved`)

On 87290e9e the per-step `Spec.ChainStepSummary.dexConservedPres` is
`ChainDexConserved c1 → ChainDexConserved c2` with no side condition (the `creditTradeFee` wrap and
`rewardBps` are gone), and it does not use the receipt bounds or the per-market S1(a) ADL
invariants. So `ChainDexConserved` is inductive on its own along `PercolatorAgaveTrace`.

The one hypothesis kept is upstream's `Promises.InboundPdasAvoidVault`, a property of the trace
parameters (not of the start state): `PercolatorAgaveStep.stepSummary` needs it to show
`df.vaultPdaKey ∉ signers` on `inboundCpi` / `matcherTx` steps, which is a premise of the dispatch
summary `HandlerFrames.dispatch_chainStepSummary`. -/

/-- The dex-only start state. On 87290e9e this is exactly `Spec.ChainDexConserved` (before, it also
    carried `ChainDexMktRewBpsLe`, which upstream deleted). Nothing about receipts or ADL state. -/
def ChainDexOnlyInv (df : DeploymentFacts) (c : Chain) : Prop :=
  Spec.ChainDexConserved df c

/-- The full upstream invariant implies the dex-only one. -/
theorem chainDexOnlyInv_of_globalInv {df : DeploymentFacts} {c : Chain}
    (h : Promises.ChainGlobalInv df c) : ChainDexOnlyInv df c :=
  h.1

/-- One `PercolatorAgaveStep` preserves `ChainDexOnlyInv` (dispatch obligation discharged by
    upstream `HandlerFrames.dispatch_chainStepSummary`; `hAvoid` is the upstream signer condition
    `PercolatorAgaveStep.stepSummary` needs to rule the vault PDA out as an inbound signer). -/
theorem chainDexOnlyInv_step
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₁ c₂ : Chain} {signers : List Pubkey}
    (hAvoid : Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hS : Promises.PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c₁ c₂ signers)
    (h : ChainDexOnlyInv df c₁) : ChainDexOnlyInv df c₂ := by
  rcases hS.stepSummary (HandlerFrames.dispatch_chainStepSummary df tcb) hAvoid with ⟨w⟩
  exact w.core.dexConservedPres h

/-- **Dex-only trace theorem.** Along any `PercolatorAgaveTrace`, `ChainDexConserved` is preserved,
    starting only from `ChainDexConserved` (no receipt bounds, no S1(a) ADL invariants). -/
theorem chainDexOnlyInv_trace
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₀ cₙ : Chain}
    (hAvoid : Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hCons₀ : Spec.ChainDexConserved df c₀)
    (hTr : Promises.PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ChainDexOnlyInv df cₙ := by
  induction hTr with
  | refl => exact hCons₀
  | step _ hS ih => exact chainDexOnlyInv_step df tcb hAvoid hS ih

/-- **Dex-only `ChainDexConserved` trace theorem** (the four-bucket form). -/
theorem chainDexConserved_trace_dexOnly
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₀ cₙ : Chain}
    (hAvoid : Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hCons₀ : Spec.ChainDexConserved df c₀)
    (hTr : Promises.PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    Spec.ChainDexConserved df cₙ :=
  chainDexOnlyInv_trace df tcb hAvoid hCons₀ hTr

/-- Reader form of the dex-only trace theorem: `C + I + R + F = V ≤ T` at every end state. -/
theorem chainDexConserved_readers_trace_dexOnly
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₀ cₙ : Chain}
    (hAvoid : Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hCons₀ : Spec.ChainDexConserved df c₀)
    (hTr : Promises.PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    chainDexC df cₙ + chainDexI df cₙ + chainDexR df cₙ + chainDexF df cₙ = chainDexV df cₙ ∧
    chainDexV df cₙ ≤ chainSplVaultBalance df cₙ :=
  chainDexConserved_readers (chainDexConserved_trace_dexOnly df tcb hAvoid hCons₀ hTr)

/-- Trace-level reading from a `ChainGlobalInv` start (ticks, external txs, user txs, inbound CPIs,
    matcher txs): every end state satisfies `ChainDexConserved`. Derived from the dex-only theorem
    (only the first conjunct of `ChainGlobalInv` is used). The only side condition is upstream's
    own: allowed inbound-CPI PDAs avoid the vault PDA. -/
theorem chainDexConserved_readers_trace
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₀ cₙ : Chain}
    (hAvoid : Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hInv₀ : Promises.ChainGlobalInv df c₀)
    (hTr : Promises.PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    Spec.ChainDexConserved df cₙ :=
  chainDexConserved_trace_dexOnly df tcb hAvoid hInv₀.1 hTr

/-- The existing `ChainGlobalInv` trace theorem is a special case of the dex-only one. -/
theorem chainDexConserved_readers_trace_of_dexOnly
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₀ cₙ : Chain}
    (hAvoid : Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hInv₀ : Promises.ChainGlobalInv df c₀)
    (hTr : Promises.PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    Spec.ChainDexConserved df cₙ :=
  chainDexConserved_readers_trace df tcb hAvoid hInv₀ hTr

/-- Cross-check: the dex-only theorem agrees with upstream's own
    `PercolatorAgaveTrace.preserves_globalInv` on a `ChainGlobalInv` start. -/
theorem chainDexConserved_readers_trace_upstream
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₀ cₙ : Chain}
    (hAvoid : Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hInv₀ : Promises.ChainGlobalInv df c₀)
    (hTr : Promises.PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    Spec.ChainDexConserved df cₙ :=
  (Promises.PercolatorAgaveTrace.preserves_globalInv
    (HandlerFrames.dispatch_chainStepSummary df tcb) hAvoid hTr hInv₀).1

/-- Non-vacuity of the dex-only start on the mainnet-key witness. -/
theorem wChain_dexOnlyInv :
    ChainDexOnlyInv MainnetFacts.mainnetDeploymentFacts wChain :=
  wChain_dexConserved

/-! #### Strictness witness: the dex-only start is strictly weaker than `ChainGlobalInv`

1ec11db removed the core `InsReceipt` account (insurance LP shares live in the external
`InsuranceModule` program) and the receipt clause of `ChainGlobalInv`, so the 74d0e1ba orphan-receipt
witness no longer applies. `wChainR` is now `wChain` plus one live 400-byte `Market` account whose
immutable fronting cap `maxFrontBps = 10001 > BPS_DEN` (all other bytes 0). `ChainDexConserved`
still holds (dex and vault unchanged), but `ChainMktMaxFrontValid` fails on that market, so
`ChainGlobalInv` fails. The dex-only theorem applies from `wChainR`; the old one does not. -/

/-- Key of the malformed live market (not a mainnet key). -/
def wRcptKey : Pubkey := ⟨1, 2, 3, 4⟩

/-- Market bytes: magic "MKTP", `maxFrontBps` (u16 @6) = 10001 > `BPS_DEN`; other bytes 0. -/
def wRcptByte (i : Nat) : UInt8 :=
  if i < 4 then leByte MAGIC_MARKET.toUInt64 i
  else if i = 6 then leByte 10001 0
  else if i = 7 then leByte 10001 1
  else 0

def wRcptData : ByteArray := ByteArray.mk (Array.ofFn (n := 400) fun i => wRcptByte i.val)

def wRcptAcct : ChainAcct :=
  { key := wRcptKey, owner := MainnetFacts.MAINNET_PERCOLATOR_PROG,
    lamports := 1_000_000, data := wRcptData }

theorem wRcptData_size : wRcptData.size = 400 := Array.size_ofFn

def wChainR : Chain where
  accts := fun k => if k = wRcptKey then some wRcptAcct else wChain.accts k
  keysConsistent := by
    intro k a h
    by_cases h0 : k = wRcptKey
    · subst h0; simp only [↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp only [h0, ↓reduceIte] at h; exact wChain.keysConsistent k a h

theorem wChainR_other {k : Pubkey} (hk : k ≠ wRcptKey) : wChainR.accts k = wChain.accts k := by
  simp only [wChainR, hk, ↓reduceIte]

theorem wChainR_rcpt : wChainR.accts wRcptKey = some wRcptAcct := by
  simp only [wChainR, ↓reduceIte]

/-- The extra account on `wChainR` IS a live `Market` of the mainnet program (so the per-market
    clauses of `ChainGlobalInv` are not vacuous on it). -/
theorem wRcptAcct_live :
    Spec.isLiveMktAcct MainnetFacts.mainnetDeploymentFacts.percProgId wRcptAcct :=
  ⟨rfl, wRcptData_size, by decide +kernel⟩

theorem wChainR_dexOnlyInv :
    ChainDexOnlyInv MainnetFacts.mainnetDeploymentFacts wChainR := by
  have hD : MainnetFacts.mainnetDeploymentFacts.dexKey ≠ wRcptKey := by decide
  have hV : MainnetFacts.mainnetDeploymentFacts.vaultTokKey ≠ wRcptKey := by decide
  obtain ⟨hTok, d, v, hd, rest⟩ := wChain_dexConserved
  obtain ⟨hl, hm, hp, h4, hv, rest⟩ := rest
  exact ⟨hTok, d, v, by rw [wChainR_other hD]; exact hd, hl, hm, hp, h4,
    by rw [wChainR_other hV]; exact hv, rest⟩

/-- `ChainGlobalInv` fails on `wChainR` (the live market violates `ChainMktMaxFrontValid`:
    `maxFrontBps = 10001 > BPS_DEN = 10000`). -/
theorem wChainR_not_globalInv :
    ¬ Promises.ChainGlobalInv MainnetFacts.mainnetDeploymentFacts wChainR := by
  rintro ⟨_, hMkts⟩
  obtain ⟨_, _, hFr, _⟩ := hMkts wRcptKey wRcptAcct wChainR_rcpt
  have hLe := (hFr wRcptAcct_live).1
  have hBps : (Spec.acctMktMaxFrontBps wRcptAcct).toNat = 10001 := by decide +kernel
  rw [hBps] at hLe
  exact absurd hLe (by decide)

/-- **Strictness**: there is a mainnet-key chain satisfying the dex-only start (and the real
    mainnet inbound-PDA side condition) but not `ChainGlobalInv`. -/
theorem dexOnly_strictly_weaker :
    ChainDexOnlyInv MainnetFacts.mainnetDeploymentFacts wChainR ∧
    ¬ Promises.ChainGlobalInv MainnetFacts.mainnetDeploymentFacts wChainR ∧
    Promises.InboundPdasAvoidVault MainnetFacts.mainnetDeploymentFacts
      MainnetFacts.mainnetAllowedInboundPdas :=
  ⟨wChainR_dexOnlyInv, wChainR_not_globalInv, mainnet_inboundAvoidVault⟩

end Percolator.ChainBuckets
