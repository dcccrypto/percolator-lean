/-
  Percolator.ChainBuckets — V2.2 port helper (M2 StakeMath / M5 NftMath bridges onto 9a1eedf4).

  Upstream 9a1eedf4 deleted `Percolator.UserSecurityWorld` (the `World` record, `WorldInv` and the
  byte readers `worldDex{C,I,R,S,F,V}` / `worldSplVaultBalance`). Its replacement is the persistent
  account database `LeanSVM.Verify.Chain` with the core invariant
  `Percolator.Verify.ChainCommit.ChainDexConserved df c`
  (`C + I + R + S + F = V ∧ V ≤ splAmount vault`, plus the dex / vault structural binding),
  preserved over every `ChainBridge.PercolatorBoundedTrace` step by
  `InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4`.

  This module gives the Chain analogue of the old `worldDex*` readers. They are TOTAL functions
  (`Chain.acctOrEmpty`) that read the REAL compiled core bytes:
    * `chainDex{C,I,R,S,F,V} df c` — the u64 bucket fields of the dex account at `df.dexKey`
      (same `DexOff` offsets the old `worldDex*` readers used),
    * `chainSplVaultBalance df c` — the SPL Token v1 `amount` (byte 64) of the vault token account
      at `df.vaultTokKey` (same field as the old `worldSplVaultBalance = splBalance … vaultTokBase`).
  `chainDexConserved_readers` turns `ChainDexConserved df c` into the two bucket facts on these
  readers; `chainDexConserved_readers_trace` lifts that along any `PercolatorBoundedTrace`.

  NON-VACUITY: `wChain` is a concrete `Chain` holding a dex account at the REAL mainnet
  `MAINNET_DEX` key and an initialized SPL Token v1 vault at the REAL `MAINNET_VAULT_PDA`, for
  `df = MainnetFacts.mainnetDeploymentFacts`; `wChain_dexConserved` proves `ChainDexConserved` on it
  with non-trivial buckets C=100, I=50, R=30, S=15, F=5, V=200, T=250.

  STRICTLY PURE KERNEL: `[propext, Classical.choice, Quot.sound]` only. No sorry, no axiom,
  no native_decide, no bv_decide, no maxHeartbeats.
-/
import Percolator.Verify.InsReceiptSum
import Percolator.Verify.MainnetFacts

namespace Percolator.ChainBuckets

open LeanSVM.Verify
open Percolator
open Percolator.Verify

/-! ### Total byte readers on `Chain` (mirror of the deleted `worldDex*` / `worldSplVaultBalance`) -/

def chainDexV (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.vaultBalance.toNat).toNat
def chainDexC (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.totalCapital.toNat).toNat
def chainDexI (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.totalInsurance.toNat).toNat
def chainDexR (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.totalResidual.toNat).toNat
def chainDexS (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.totalSurplus.toNat).toNat
def chainDexF (df : DeploymentFacts) (c : Chain) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty df.dexKey).data DexOff.totalRewards.toNat).toNat

/-- Real SPL Token v1 vault balance (`amount` u64 at byte 64 of the account at `df.vaultTokKey`). -/
def chainSplVaultBalance (df : DeploymentFacts) (c : Chain) : Nat :=
  (c.acctOrEmpty df.vaultTokKey).splAmount.toNat

theorem acctOrEmpty_of_some {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty; rw [h]

/-- The upstream core invariant `ChainDexConserved` gives Toly's conservation form on the total
    readers: `C + I + R + S + F = V` and `V ≤ T_actual`. -/
theorem chainDexConserved_readers {df : DeploymentFacts} {c : Chain}
    (h : ChainCommit.ChainDexConserved df c) :
    chainDexC df c + chainDexI df c + chainDexR df c + chainDexS df c + chainDexF df c =
      chainDexV df c ∧
    chainDexV df c ≤ chainSplVaultBalance df c := by
  obtain ⟨dexAcct, vaultAcct, _, hDex, hVault, _, _, _, _, _, _, _, _, hStock, hBacked⟩ := h
  unfold chainDexC chainDexI chainDexR chainDexS chainDexF chainDexV chainSplVaultBalance
  rw [acctOrEmpty_of_some hDex, acctOrEmpty_of_some hVault]
  exact ⟨hStock, hBacked⟩

/-- Trace-level reading: from any start state satisfying the upstream watched-invariant bundle,
    every `PercolatorBoundedTrace` end state still satisfies the reader conservation facts
    (via `InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4`, hypotheses exactly its own). -/
theorem chainDexConserved_readers_trace
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u) (hInboundNeU : ∀ k, allowedInboundPdas k → k ≠ u)
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ChainCommit.ChainWatchInv df u pKey mKey rKey c₀)
    (hBnd₀ : InsReceiptSum.ChainReceiptsBounded df mKey c₀)
    (hRecPos₀ : 0 < ChainCommit.chainInsReceiptShares c₀ rKey)
    (hTr : ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ChainCommit.ChainDexConserved df cₙ :=
  (InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4 df tcb
    hNotAllowed hInboundNeU hInboundNeVault hInv₀ hBnd₀ hRecPos₀ hTr).1.1

/-! ### Non-vacuity witness on the real mainnet dex / vault keys -/

/-- Little-endian byte `k` (0..7) of a u64. -/
def leByte (x : UInt64) (k : Nat) : UInt8 := (x >>> (8 * k).toUInt64).toUInt8

/-- Byte `j` (0..31) of a pubkey laid out as 4 little-endian u64 words. -/
def pkByte (p : Pubkey) (j : Nat) : UInt8 :=
  if j < 8 then leByte p.w0 j
  else if j < 16 then leByte p.w1 (j - 8)
  else if j < 24 then leByte p.w2 (j - 16)
  else leByte p.w3 (j - 24)

/-- Dex bytes: magic, vault PDA pubkey and the six bucket fields; all other bytes 0. -/
def wDexByte (i : Nat) : UInt8 :=
  if i < 4 then leByte MAGIC_DEX.toUInt64 i
  else if 72 ≤ i ∧ i < 104 then pkByte MainnetFacts.MAINNET_VAULT_PDA (i - 72)
  else if 160 ≤ i ∧ i < 168 then leByte 200 (i - 160)   -- V
  else if 168 ≤ i ∧ i < 176 then leByte 100 (i - 168)   -- C
  else if 176 ≤ i ∧ i < 184 then leByte 50 (i - 176)    -- I
  else if 184 ≤ i ∧ i < 192 then leByte 30 (i - 184)    -- R
  else if 192 ≤ i ∧ i < 200 then leByte 15 (i - 192)    -- S
  else if 200 ≤ i ∧ i < 208 then leByte 5 (i - 200)     -- F
  else 0

/-- SPL Token v1 vault bytes: owner = vault PDA, amount = 250, no delegate, state 1, not native. -/
def wVaultByte (i : Nat) : UInt8 :=
  if 32 ≤ i ∧ i < 64 then pkByte MainnetFacts.MAINNET_VAULT_PDA (i - 32)
  else if 64 ≤ i ∧ i < 72 then leByte 250 (i - 64)
  else if i = 108 then 1
  else 0

def wDexData : ByteArray := ByteArray.mk (Array.ofFn (n := 208) fun i => wDexByte i.val)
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

theorem byteArrayRead_mk_ofFn (n : Nat) (f : Fin n → UInt8) (i : Nat) (hi : i < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) i = f ⟨i, hi⟩ := by
  unfold byteArrayRead
  have hsz : (ByteArray.mk (Array.ofFn f)).size = n := Array.size_ofFn
  simp only [hsz, hi, ↓reduceDIte]
  change (Array.ofFn f)[i]'(by rw [Array.size_ofFn]; exact hi) = f ⟨i, hi⟩
  exact Array.getElem_ofFn (h := by rw [Array.size_ofFn]; exact hi)

theorem wDex_read (i : Nat) (hi : i < 208) : byteArrayRead wDexData i = wDexByte i :=
  byteArrayRead_mk_ofFn 208 (fun j => wDexByte j.val) i hi

theorem wVault_read (i : Nat) (hi : i < 165) : byteArrayRead wVaultData i = wVaultByte i :=
  byteArrayRead_mk_ofFn 165 (fun j => wVaultByte j.val) i hi

theorem wDexData_size : wDexData.size = 208 := Array.size_ofFn
theorem wVaultData_size : wVaultData.size = 165 := Array.size_ofFn

/-- **Non-vacuity**: `ChainDexConserved` holds on `wChain` for the REAL mainnet deployment facts.
    Byte reads are closed by kernel evaluation (`decide +kernel`, no extra axiom). -/
theorem wChain_dexConserved :
    ChainCommit.ChainDexConserved MainnetFacts.mainnetDeploymentFacts wChain := by
  refine ⟨wDexAcct, wVaultAcct, rfl, wChain_dex, wChain_vault, rfl, wDexData_size, ?_, ?_,
    ⟨rfl, wVaultData_size, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show byteArrayReadU32 wDexData 0 = MAGIC_DEX
    decide +kernel
  · show byteArrayReadPubkey wDexData 72 = MainnetFacts.MAINNET_VAULT_PDA
    decide +kernel
  · show byteArrayRead wVaultData 108 = 1
    decide +kernel
  · show byteArrayReadPubkey wVaultData 32 = MainnetFacts.MAINNET_VAULT_PDA
    decide +kernel
  · show byteArrayReadU32 wVaultData 72 = 0
    decide +kernel
  · show byteArrayReadU32 wVaultData 109 = 0
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- The readers on the witness: C=100, I=50, R=30, S=15, F=5, V=200, T=250 (all non-zero, V < T). -/
theorem wChain_readers :
    chainDexC MainnetFacts.mainnetDeploymentFacts wChain = 100 ∧
    chainDexI MainnetFacts.mainnetDeploymentFacts wChain = 50 ∧
    chainDexR MainnetFacts.mainnetDeploymentFacts wChain = 30 ∧
    chainDexS MainnetFacts.mainnetDeploymentFacts wChain = 15 ∧
    chainDexF MainnetFacts.mainnetDeploymentFacts wChain = 5 ∧
    chainDexV MainnetFacts.mainnetDeploymentFacts wChain = 200 ∧
    chainSplVaultBalance MainnetFacts.mainnetDeploymentFacts wChain = 250 := by
  have hD : wChain.acctOrEmpty MainnetFacts.mainnetDeploymentFacts.dexKey = wDexAcct :=
    acctOrEmpty_of_some wChain_dex
  have hV : wChain.acctOrEmpty MainnetFacts.mainnetDeploymentFacts.vaultTokKey = wVaultAcct :=
    acctOrEmpty_of_some wChain_vault
  unfold chainDexC chainDexI chainDexR chainDexS chainDexF chainDexV chainSplVaultBalance
    ChainAcct.splAmount
  rw [hD, hV]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end Percolator.ChainBuckets
