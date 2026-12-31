import LeanSVM.Verify.WitnessAuto
import Percolator.Reward.Proofs.InitRewardPromises

/-!
# Percolator.Reward.Proofs.InitRewardWitness

Op 0 `InitReward`: a setup that works, and is refused without the config's signature.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.InitReward

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Records Percolator.Reward.Audit.InitReward

abbrev wPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev wConfig : Pubkey := ⟨10, 11, 12, 13⟩
abbrev wCore : Pubkey := ⟨20, 21, 22, 23⟩
abbrev wDex : Pubkey := ⟨30, 31, 32, 33⟩
abbrev wMarket : Pubkey := ⟨40, 41, 42, 43⟩
abbrev wQuoteMint : Pubkey := ⟨50, 51, 52, 53⟩
abbrev wQuoteVault : Pubkey := ⟨60, 61, 62, 63⟩
abbrev wTargetMint : Pubkey := ⟨70, 71, 72, 73⟩
abbrev wTargetEscrow : Pubkey := ⟨80, 81, 82, 83⟩
/-- The address of `["rewm", wConfig]` under `wPid`, bump 253. -/
def wAuthority : Pubkey := byteArrayReadPubkey ⟨#[61, 160, 44, 135, 121, 219, 216, 147, 60, 79, 238, 172, 172, 153, 218,
  128, 99, 238, 3, 60, 75, 127, 175, 127, 133, 29, 219, 64, 85, 1, 186, 176]⟩ 0

/-- A dex with the magic and the quote mint. It allows no freeze authority. -/
def dexData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_DEX ++ [0, 0, 0, 0] ++ pubkeyToBytes wQuoteMint ++ List.replicate 40 0⟩⟩

/-- A market of that dex, number 7, which pays the reward authority. -/
def marketData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_MARKET ++ [0, 0, 0, 0] ++ u64ToLeBytes 7 ++ pubkeyToBytes wDex ++ List.replicate 32 0 ++
    pubkeyToBytes wAuthority ++ List.replicate 312 0⟩⟩

def mintData : ByteArray := ⟨⟨List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0⟩⟩

def vaultData (mint : Pubkey) : ByteArray :=
  ⟨⟨pubkeyToBytes mint ++ pubkeyToBytes wAuthority ++ List.replicate 44 0 ++ [1] ++ List.replicate 56 0⟩⟩

def chain : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, ⟨⟨List.replicate 368 0⟩⟩, false⟩, ⟨wCore, Pubkey.zero, 1, ByteArray.empty, true⟩,
     ⟨wDex, wCore, 1000, dexData, false⟩, ⟨wMarket, wCore, 1000, marketData, false⟩,
     ⟨wQuoteMint, splTokenProgId, 1000, mintData, false⟩,
     ⟨wQuoteVault, splTokenProgId, 1000, vaultData wQuoteMint, false⟩,
     ⟨wTargetMint, splTokenProgId, 1000, mintData, false⟩,
     ⟨wTargetEscrow, splTokenProgId, 1000, vaultData wTargetMint, false⟩]

def metas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wCore, false⟩, ⟨wDex, false⟩, ⟨wMarket, false⟩, ⟨wAuthority, false⟩, ⟨wQuoteMint, false⟩,
    ⟨wQuoteVault, false⟩, ⟨wTargetMint, false⟩, ⟨wTargetEscrow, false⟩, ⟨splTokenProgId, false⟩]

def initIx : ByteArray := ⟨⟨[0] ++ u64ToLeBytes 100 ++ u64ToLeBytes 1000 ++ u64ToLeBytes 1000000 ++
  u64ToLeBytes 1⟩⟩

theorem fits (sg : List Pubkey) (short : sg = [wConfig] ∨ sg = []) : AgaveTxBounds chain metas sg initIx := by
  unfold AgaveTxBounds
  rcases short with rfl | rfl <;> decide +kernel

def attempt (sg : List Pubkey) (short : sg = [wConfig] ∨ sg = []) : Call :=
  { c := chain, pid := wPid, sg, ix := initIx, metas, cpi := defaultCpiHandler, linked := [],
    returns := fun _ _ => none, enough := by decide, fits := fits sg short, opcode := by decide +kernel,
    policy := defaultCpiHandler_satisfies_cpiPolicyNested wPid, unlinked := unlinked_nil }

theorem ready : Ready (attempt [wConfig] (Or.inl rfl)) := by
  refine
    { usual := ⟨rfl, by unfold Attempt.Distinct; decide +kernel, by decide +kernel⟩
      funded := fun a listed => ?_
      config := ⟨List.mem_singleton.mpr rfl, by change metaIsWritable metas wConfig = true; decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      dex := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      market := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      authority := ⟨253, by unfold CanonicalBump; decide +kernel⟩
      vaults := ⟨by decide +kernel, ?_, ?_⟩
      mints := ?_
      numbers := by unfold LimitsOk; decide +kernel }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · unfold EmptyVault
    decide +kernel
  · unfold EmptyVault
    decide +kernel
  · unfold IsMint NoFreeze TargetAllowed
    decide +kernel

theorem promisesNV : PromisesNV := by
  refine ⟨attempt [wConfig] (Or.inl rfl), attempt [] (Or.inr rfl), ready, setUpWorks _ ready, rfl, rfl, rfl, rfl,
    List.not_mem_nil, fun ok => ?_⟩
  exact List.not_mem_nil (setUpOnce _ ok).1

end Percolator.Reward.Proofs.InitReward
