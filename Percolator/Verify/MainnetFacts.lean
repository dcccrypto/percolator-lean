/-
  Percolator.Verify.MainnetFacts
  Concrete Solana Mainnet-Beta v2 `DeploymentFacts` (`mainnetDeploymentFacts`),
  1-hypothesis `PercolatorTCB` (`mainnetPercolatorTCB`), v2 ELF SHA-256 digests,
  and W4 `ProgramDataExec.LoaderLinkedTrace` / `CertifiedElfBinding` helpers.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.OracleAdapter
import Percolator.OracleAmmMatcher
import Percolator.RewardModule

namespace Percolator.Verify.MainnetFacts

open LeanSVM
open LeanSVM.Verify
open Percolator
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: MAINNET-BETA DEPLOYED PROGRAM & ACCOUNT PUBKEYS
    =========================================================================== -/

/-- `EUj4Jj8SY3MpkboazJWLeUMmZjCAwwaUhkAGXZQNfLnB` (`percolator.so`). -/
def MAINNET_PERCOLATOR_PROG : Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
/-- `BTJX41YamU8Y74FCcUGMGbjxwamrc2artBUvViF9Tyoz` (`oracle_adapter.so`). -/
def MAINNET_ORACLE_ADAPTER_PROG : Pubkey :=
  ⟨0x4f6adbcd32c7519b, 0x073c6aa8e2e04e25, 0x5fde89c6d82ab472, 0x1573318d7419a4f2⟩
/-- `D9P5AejHuUh2ztuiGsey4qdBiUnMYwYN3SrGDr1ZAgo7` (`oracle_amm_matcher.so`). -/
def MAINNET_AMM_MATCHER_PROG : Pubkey :=
  ⟨0xeec8bd8da6d871b4, 0xaba48eb04570f604, 0x1b2bfd8b81296c54, 0x9695bf741aae0fba⟩
/-- `CH9WNijiS9p6bKfSEgpHXujAJuxUJ29rgynZuZst9Utv` (`reward_module.so`). -/
def MAINNET_REWARD_MODULE_PROG : Pubkey :=
  ⟨0x86648c94a87793a7, 0xbdd2ab928dedeb4e, 0xdbf1440e8856cb30, 0x3ff7f0255055e60b⟩
/-- `A3Mu2nQdjJXhJkuUDBbF2BdvgDs5KodNE9XsetXNMrCK` (upgrade authority & bounty prize owner). -/
def MAINNET_UPGRADE_AUTHORITY : Pubkey :=
  ⟨0x3ae798a5ecf85386, 0x16d6422bede3dacd, 0x4b7fb7c7e730be74, 0xe405fe116066aa39⟩
/-- Protected owner of Prizes 1–3 (`A3Mu2nQdjJXhJkuUDBbF2BdvgDs5KodNE9XsetXNMrCK`). -/
abbrev MAINNET_BOUNTY_OWNER : Pubkey := MAINNET_UPGRADE_AUTHORITY
/-- `6ogqEo6qbCY5dmjkBQNXntoESE4HDHwKQGnushbPysFn` (deployed DEX account). -/
def MAINNET_DEX : Pubkey :=
  ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
/-- `6QpiiVPG5vZxuecBpfanwaJk5n3ppmfn4DHGx4ud8xoU` (vault PDA `["dvlt", dex]`, bump `255`). -/
def MAINNET_VAULT_PDA : Pubkey :=
  ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩
def MAINNET_VAULT_BUMP : UInt8 := 255
/-- `EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v` (classic SPL Token v1 USDC mint). -/
def MAINNET_USDC_MINT : Pubkey :=
  ⟨0x3aaddbbef37afac6, 0x3174c9ab6af3653d, 0xe4e0f6d2c2e4bbb1, 0x615d2f450302a67c⟩
/-- `4EWHoCLweWAbb1DZ2sUfLRLnL9xvNJEwhnekaV7qthAp` (BTC-PERP market). -/
def MAINNET_BTC_MARKET : Pubkey :=
  ⟨0xa49fdf60a9ba0830, 0x12b1f06e9cafc873, 0x04f5e2a99538407a, 0x11c5a0fd5925ac0d⟩
/-- `74R9JRiAPgt1J7Aq9UVS2uhzY8hNds6J5tEjGwqAbB16` (ETH-PERP market). -/
def MAINNET_ETH_MARKET : Pubkey :=
  ⟨0x2615daeea529065a, 0xdf601bb57f62d9d1, 0x1035c3d58fa067d7, 0x4d87929388ac2365⟩
/-- `9LzCRhTBJX4dWydKXE9qiXPzn6W6Hu81X1nckj2nvmeJ` (Prize 1: BTC insurance receipt). -/
def MAINNET_PRIZE1_BTC_INS : Pubkey :=
  ⟨0x30ebd2572134fc7b, 0x237d6b27ffd8623f, 0x6db58c5de0b1ed5f, 0x5b25dc54100f7fb1⟩
/-- `H5pNGMeRz4w6C2xPRUtbyqM7VYfvsakB65H6NQjUZCxF` (Prize 2: ETH insurance receipt). -/
def MAINNET_PRIZE2_ETH_INS : Pubkey :=
  ⟨0xc6a14f8426dff6ee, 0x904718a9f36f9232, 0x2148e5f6017f6c50, 0x403834f24e255124⟩
/-- `4oqFBi5VnGrUiwPEC8SZ9kJXHQi2QSucCBQE3TtGMMj7` (Prize 3: idle non-delegated portfolio). -/
def MAINNET_PRIZE3_LOOSE : Pubkey :=
  ⟨0xcfc58f490b549238, 0x063a18821545790b, 0x3a5feda9044d05ed, 0xca58cc7165444cdc⟩
/-- `9vtoSvrhv5vw7qt6oUdBw835B4pejrmbjWmie3uz2RMh` (Prize 4: cross-margined portfolio). -/
def MAINNET_PRIZE4_CROSS : Pubkey :=
  ⟨0x2e62480883d9ab84, 0x8674823474569aa8, 0xb67f9812c8af92ca, 0x485d8be3b23ae2e4⟩
/-- `FZ2C2kHZAumbmW4fSTgPbFbYYsHEwGEoBNDzVSW5UUCQ` (Prize 5: AMM LP portfolio). -/
def MAINNET_PRIZE5_AMM : Pubkey :=
  ⟨0xc6d1d8a2708c37d8, 0xca5d6463c4dec5fc, 0x50c025c0d65ecab3, 0x3946ed4fbf8bccf9⟩
/-- `4HR2xFz3Vwkn6dMgycw6bz3AcEqc5oYCBvoSRGssW1Ks` (BTC oracle adapter config). -/
def MAINNET_BTC_ADAPTER_CFG : Pubkey :=
  ⟨0x734f38825787c730, 0x80ee0129adb72197, 0xaf5c872786080380, 0xee93655be57dbc03⟩
/-- `A1ToqVrH6XD7iosT64CjFRNuowuxfHhaToysa8m7vace` (ETH oracle adapter config). -/
def MAINNET_ETH_ADAPTER_CFG : Pubkey :=
  ⟨0x597a61e8627ed785, 0xdc9912fa03cc2d08, 0x61780d5ae2052707, 0x1f8a2daa74e4a38c⟩
/-- `CB8HJt554EkZyqnVi86dj32uX75DScTYF2gJDmZuSAZD` (BTC oracle auth PDA, bump `254`). -/
def MAINNET_BTC_ORACLE_AUTH : Pubkey :=
  ⟨0x4e8458c7dd9808a6, 0x1e6025678659a81d, 0xbb86ed3f534c86a7, 0xb8e2b88f18f8cf14⟩
/-- `FFNcaoKdB68cGVPZo5WFzTY4S64dYH9KwTR6PxzZu5QY` (ETH oracle auth PDA, bump `255`). -/
def MAINNET_ETH_ORACLE_AUTH : Pubkey :=
  ⟨0x0331790ecf2fb2d3, 0xf5ec0c9afaeabefc, 0x45fb8d8c6b8961af, 0x65c8e107e61d0a35⟩
/-- `5CjsnHViXk6Nvj8hoGSW54W9YhggxzTggMsHitRxbAzx` (BTC reward module config). -/
def MAINNET_BTC_REW_CFG : Pubkey :=
  ⟨0xfecdd92cba9d703e, 0x8501f47124c967b0, 0xdf6742705fa0229c, 0x651bb723e7022787⟩
/-- `2FMCzrsec1i2ZdXxHyRzfdy7KXSaahBkZCMyauehraEM` (ETH reward module config). -/
def MAINNET_ETH_REW_CFG : Pubkey :=
  ⟨0x28c9d5338daa8812, 0xe897da907c0b9b7a, 0x64e69aa711c0f391, 0x725c5cbe2d7ff31e⟩
/-- `5sLxvxpiby1aCAYgten2XYv2CFM4eGXHpos9scsqPj2m` (BTC reward module auth PDA, bump `255`). -/
def MAINNET_BTC_REW_AUTH : Pubkey :=
  ⟨0xc56e7a74a45c5448, 0xe8658d92ffdc4538, 0x208f2ca138453056, 0xbec7708975f5cce8⟩
/-- `FAGAXqJ965gpxLEUK8MK45GcamCFgbgTaTpUkiZD4BWk` (ETH reward module auth PDA, bump `254`). -/
def MAINNET_ETH_REW_AUTH : Pubkey :=
  ⟨0xb5a3766999fd62d2, 0x7bbee0498d0baddc, 0xeb6757bea30872e8, 0x1d3e5a06f07f3297⟩

/-! ===========================================================================
    SECTION 2: VERIFIED v2 ELF SHA-256 DIGESTS (`sha256sum build/*.so`)
    =========================================================================== -/

def V2_PERCOLATOR_ELF_SHA256       : String := "0fc730ce249ab94cd04fa5ceb975ad483e1b418539c69569139f04adb9edd3e4"
def V2_ORACLE_ADAPTER_ELF_SHA256   : String := "801830f6b451b4a1d2cadc76dc17f72a0b84b89dbe6477b83b04402bf78fa45d"
def V2_REWARD_MODULE_ELF_SHA256    : String := "be86c43e88dbfae29a99f1fd2f23cb8e4a0e5663c46ba83525c2bd0c16578521"
def V2_INSURANCE_MODULE_ELF_SHA256 : String := "30bde70eede407feb85f42182e187493317e034d0fbcc49a6bb1e26cdffe5314"
def V2_AMM_MATCHER_ELF_SHA256      : String := "68624c5d04f53fcd7c7ed2004f17a9c7320e02f5c9af5bf6e4d1814bb48efb7f"
def V2_VAULT_ELF_SHA256            : String := "b7642c098be9ad83000e32bb34202012d8f51316f16150777014033323989ef9"
def V2_EWMA_ORACLE_ELF_SHA256      : String := "7565a2479decc2e84cbd1cade31484ac3e012dac07747a0cd480d9822a7d104a"
def V2_LIMIT_MATCHER_ELF_SHA256    : String := "5782a0f7c675718c4a804abc84e4516896cc4f2c6330e4ade6294cd35fdb49a6"
def V2_MATCHER_ELF_SHA256          : String := "641f24246afcccb768130d6d87c2679a72fb56fc054aae1ce7065c1c13b704d8"

abbrev MAINNET_PERCOLATOR_ELF_SHA256       : String := V2_PERCOLATOR_ELF_SHA256
abbrev MAINNET_ORACLE_ADAPTER_ELF_SHA256   : String := V2_ORACLE_ADAPTER_ELF_SHA256
abbrev MAINNET_REWARD_MODULE_ELF_SHA256    : String := V2_REWARD_MODULE_ELF_SHA256
abbrev MAINNET_INSURANCE_MODULE_ELF_SHA256 : String := V2_INSURANCE_MODULE_ELF_SHA256
abbrev MAINNET_AMM_MATCHER_ELF_SHA256      : String := V2_AMM_MATCHER_ELF_SHA256

/-! ===========================================================================
    SECTION 3: DEPLOYED PDA TABLE & CONCRETE `mainnetDeploymentFacts` / `mainnetPercolatorTCB`
    =========================================================================== -/

/-- All 5 deployed `(seeds, programId)` PDA derivations across `percolator`,
    `oracle_adapter` (BTC & ETH), and `reward_module` (BTC & ETH). -/
def mainnetDeployedPdas : List (List UInt8 × List UInt8) :=
  [ (pda3SeedsBytes TAG_DEX_VAULT MAINNET_DEX MAINNET_VAULT_BUMP,
     pubkeyToBytes MAINNET_PERCOLATOR_PROG),
    (pda3SeedsBytes OracleAdapter.TAG_ORAC_AUTH MAINNET_BTC_ADAPTER_CFG 254,
     pubkeyToBytes MAINNET_ORACLE_ADAPTER_PROG),
    (pda3SeedsBytes OracleAdapter.TAG_ORAC_AUTH MAINNET_ETH_ADAPTER_CFG 255,
     pubkeyToBytes MAINNET_ORACLE_ADAPTER_PROG),
    (pda3SeedsBytes RewardModule.TAG_REW_AUTH MAINNET_BTC_REW_CFG 255,
     pubkeyToBytes MAINNET_REWARD_MODULE_PROG),
    (pda3SeedsBytes RewardModule.TAG_REW_AUTH MAINNET_ETH_REW_CFG 254,
     pubkeyToBytes MAINNET_REWARD_MODULE_PROG) ]

/-- Deployed external programs (`oracle_adapter`, `oracle_amm_matcher`, `reward_module`). -/
def mainnetIsExternalProg (k : Pubkey) : Prop :=
  k = MAINNET_ORACLE_ADAPTER_PROG ∨ k = MAINNET_AMM_MATCHER_PROG ∨ k = MAINNET_REWARD_MODULE_PROG

/-- Protected bounty owner predicate for Prizes 1–3 (`MAINNET_BOUNTY_OWNER`). -/
def mainnetIsProtectedOwner (k : Pubkey) : Prop := k = MAINNET_BOUNTY_OWNER

/-- Kernel-checked SHA-256 PDA derivations & Ed25519 off-curve proofs (ZERO hypotheses!). -/
theorem mainnetVaultPda_valid :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT MAINNET_DEX MAINNET_VAULT_BUMP)
        (pubkeyToBytes MAINNET_PERCOLATOR_PROG) = pubkeyToBytes MAINNET_VAULT_PDA ∧
    ConcreteIsOffCurvePda MAINNET_VAULT_PDA :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

theorem mainnetVaultPdaDerived :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT MAINNET_DEX MAINNET_VAULT_BUMP)
        (pubkeyToBytes MAINNET_PERCOLATOR_PROG) = pubkeyToBytes MAINNET_VAULT_PDA :=
  mainnetVaultPda_valid.1

theorem mainnetVaultPdaIsOffCurve : ConcreteIsOffCurvePda MAINNET_VAULT_PDA :=
  mainnetVaultPda_valid.2

theorem mainnetBtcOracleAuth_valid :
    pdaDerive (pda3SeedsBytes OracleAdapter.TAG_ORAC_AUTH MAINNET_BTC_ADAPTER_CFG 254)
        (pubkeyToBytes MAINNET_ORACLE_ADAPTER_PROG) = pubkeyToBytes MAINNET_BTC_ORACLE_AUTH ∧
    ConcreteIsOffCurvePda MAINNET_BTC_ORACLE_AUTH :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

theorem mainnetEthOracleAuth_valid :
    pdaDerive (pda3SeedsBytes OracleAdapter.TAG_ORAC_AUTH MAINNET_ETH_ADAPTER_CFG 255)
        (pubkeyToBytes MAINNET_ORACLE_ADAPTER_PROG) = pubkeyToBytes MAINNET_ETH_ORACLE_AUTH ∧
    ConcreteIsOffCurvePda MAINNET_ETH_ORACLE_AUTH :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

theorem mainnetBtcRewAuth_valid :
    pdaDerive (pda3SeedsBytes RewardModule.TAG_REW_AUTH MAINNET_BTC_REW_CFG 255)
        (pubkeyToBytes MAINNET_REWARD_MODULE_PROG) = pubkeyToBytes MAINNET_BTC_REW_AUTH ∧
    ConcreteIsOffCurvePda MAINNET_BTC_REW_AUTH :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

theorem mainnetEthRewAuth_valid :
    pdaDerive (pda3SeedsBytes RewardModule.TAG_REW_AUTH MAINNET_ETH_REW_CFG 254)
        (pubkeyToBytes MAINNET_REWARD_MODULE_PROG) = pubkeyToBytes MAINNET_ETH_REW_AUTH ∧
    ConcreteIsOffCurvePda MAINNET_ETH_REW_AUTH :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

/-- Bounty owner `A3Mu2n...` is provably ON the Ed25519 curve (`¬ ConcreteIsOffCurvePda`),
    discharged directly by kernel `decide` with ZERO hypotheses. -/
theorem mainnetBountyOwner_onCurve : ¬ ConcreteIsOffCurvePda MAINNET_BOUNTY_OWNER :=
  not_concreteIsOffCurvePda_of_onCurve (by decide)

/-- **1-Hypothesis `PercolatorTCB` (`mainnetPercolatorTCB`)**:
    Discharges `vaultPdaDerived`, `isOffCurve := ConcreteIsOffCurvePda`, and `vaultPdaIsOffCurve`
    by kernel `decide` — requiring ONLY the single irreducible bounded SHA-256 second-preimage
    hypothesis `vaultPdaBoundedUnique`. -/
def mainnetPercolatorTCB
    (hUnique : PdaTargetSeedUnique MAINNET_VAULT_PDA
      (pda3SeedsBytes TAG_DEX_VAULT MAINNET_DEX MAINNET_VAULT_BUMP)
      (pubkeyToBytes MAINNET_PERCOLATOR_PROG)) :
    PercolatorTCB MAINNET_PERCOLATOR_PROG MAINNET_DEX MAINNET_VAULT_PDA MAINNET_VAULT_BUMP where
  vaultPdaDerived       := mainnetVaultPdaDerived
  vaultPdaBoundedUnique := hUnique
  isOffCurve            := ConcreteIsOffCurvePda
  vaultPdaIsOffCurve    := mainnetVaultPdaIsOffCurve

/-- **CONCRETE ZERO-HYPOTHESIS v2 `DeploymentFacts` (`mainnetDeploymentFacts`)**:
    Instantiates EVERY field of v2 `DeploymentFacts` with ZERO hypotheses via
    `LeanSVM.Verify.CryptoPda` (`by decide`, 0 axioms!). -/
def mainnetDeploymentFacts : DeploymentFacts where
  percProgId                := MAINNET_PERCOLATOR_PROG
  percProgNeSpl             := by decide
  oracleAdapterId           := MAINNET_ORACLE_ADAPTER_PROG
  ammMatcherId              := MAINNET_AMM_MATCHER_PROG
  vaultProgId               := Pubkey.zero
  rewardModProgId           := MAINNET_REWARD_MODULE_PROG
  upgradeAuthority          := MAINNET_UPGRADE_AUTHORITY
  dexKey                    := MAINNET_DEX
  vaultTokKey               := MAINNET_VAULT_PDA
  vaultPdaKey               := MAINNET_VAULT_PDA
  quoteMintKey              := MAINNET_USDC_MINT
  deployedPdas              := mainnetDeployedPdas
  deployedPdasDistinct      := by
    unfold PdaListDistinct pdaListDistinct mainnetDeployedPdas
    simp only [List.map, mainnetVaultPdaDerived, mainnetBtcOracleAuth_valid.1,
      mainnetEthOracleAuth_valid.1, mainnetBtcRewAuth_valid.1, mainnetEthRewAuth_valid.1]
    decide
  isDeployedExternalProg    := mainnetIsExternalProg
  isProtectedOwner          := mainnetIsProtectedOwner
  noInboundCpiPdaAuth_holds := fun _ ownerKey pk _ _ hOwn _ _ hOff hEq => by
    rw [hEq, hOwn] at hOff
    exact mainnetBountyOwner_onCurve hOff
  ammMatcherElfSha256       := V2_AMM_MATCHER_ELF_SHA256
  ammMatcherMatchesFix      := rfl
  pythMaxFeedAgeSecs        := 60
  ammBaseSpreadBps          := 5
  coreTradeFeeBps           := 2
  ammBaseSpread_ge5         := by decide
  coreTradeFee_ge2          := by decide
  prize1BtcInsKey           := MAINNET_PRIZE1_BTC_INS
  prize2EthInsKey           := MAINNET_PRIZE2_ETH_INS
  prize3LooseKey            := MAINNET_PRIZE3_LOOSE
  prize4CrossKey            := MAINNET_PRIZE4_CROSS
  prize5AmmKey              := MAINNET_PRIZE5_AMM

/-- Non-vacuity witness for `mainnetDeploymentFacts` (ZERO hypotheses). -/
theorem mainnetDeploymentFacts_nonvacuous :
    let df := mainnetDeploymentFacts
    df.isDeployedExternalProg MAINNET_AMM_MATCHER_PROG ∧
    df.isDeployedExternalProg MAINNET_ORACLE_ADAPTER_PROG ∧
    df.isDeployedExternalProg MAINNET_REWARD_MODULE_PROG ∧
    df.isProtectedOwner MAINNET_BOUNTY_OWNER ∧
    df.deployedPdas.length = 5 :=
  ⟨Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), rfl, rfl⟩

/-! ===========================================================================
    SECTION 4: INBOUND CPI PDA SEPARATION & W4 `ProgramDataExec` HELPERS
    =========================================================================== -/

/-- The 4 external program authority PDAs authorized for inbound CPI into `percolator.so`
    (BTC/ETH `oracle_adapter` PDAs for `Op 4`, and BTC/ETH `reward_module` PDAs for `Op 21`). -/
def mainnetAllowedInboundPdas (k : Pubkey) : Prop :=
  k = MAINNET_BTC_ORACLE_AUTH ∨ k = MAINNET_ETH_ORACLE_AUTH ∨
  k = MAINNET_BTC_REW_AUTH ∨ k = MAINNET_ETH_REW_AUTH

/-- Kernel-computed inbound-PDA / vault-PDA separation (ZERO hypotheses). -/
theorem mainnetAllowedInboundPdas_ne_vault :
    ∀ k : Pubkey, mainnetAllowedInboundPdas k → k ≠ MAINNET_VAULT_PDA := by
  intro k hk; rcases hk with rfl | rfl | rfl | rfl <;> decide

/-- Kernel-computed inbound-PDA / bounty-owner separation (ZERO hypotheses). -/
theorem mainnetAllowedInboundPdas_ne_bounty_owner :
    ∀ k : Pubkey, mainnetAllowedInboundPdas k → k ≠ MAINNET_BOUNTY_OWNER := by
  intro k hk; rcases hk with rfl | rfl | rfl | rfl <;> decide

/-- W4 `CertifiedElfBinding` constructors linking concrete ELF bytes to each verified Lean 4
    program entrypoint for `LeanSVM.Verify.ProgramDataExec.LoaderLinkedTrace`. -/
def mainnetPercolatorBinding (elfBytes : ByteArray) :
    CertifiedElfBinding MAINNET_PERCOLATOR_PROG := ⟨elfBytes, Program.dispatch⟩
def mainnetOracleAdapterBinding (elfBytes : ByteArray) :
    CertifiedElfBinding MAINNET_ORACLE_ADAPTER_PROG := ⟨elfBytes, OracleAdapter.dispatch⟩
def mainnetAmmMatcherBinding (elfBytes : ByteArray) :
    CertifiedElfBinding MAINNET_AMM_MATCHER_PROG := ⟨elfBytes, OracleAmmMatcher.dispatch⟩
def mainnetRewardModuleBinding (elfBytes : ByteArray) :
    CertifiedElfBinding MAINNET_REWARD_MODULE_PROG := ⟨elfBytes, RewardModule.dispatch⟩

/-- **W4 Chain-Byte Upgrade-Authority Freeze Predicate (`mainnetAllProgramsFrozen`)**:
    Holds on `Chain` once `MAINNET_UPGRADE_AUTHORITY` (`A3Mu…`) burns upgrade authority to
    `None` (`data[12] = 0`) on all 4 deployed `BPFUpgradeableLoader` `ProgramData` accounts. -/
def mainnetAllProgramsFrozen (c : Chain) (pdPerc pdOrac pdAmm pdRew : Pubkey) : Prop :=
  (∃ a, c.accts pdPerc = some a ∧ a.isFrozenProgramData) ∧
  (∃ a, c.accts pdOrac = some a ∧ a.isFrozenProgramData) ∧
  (∃ a, c.accts pdAmm  = some a ∧ a.isFrozenProgramData) ∧
  (∃ a, c.accts pdRew  = some a ∧ a.isFrozenProgramData)

/-- **W4 Mainnet `LoaderLinkedTrace` Refinement (`mainnet_frozen_percolator_loaderLinkedTrace_refines`)**:
    Once all 4 programs are frozen (`mainnetAllProgramsFrozen`) and `pdPerc` holds the certified
    `percolator.so` ELF bytes (`mainnetPercolatorBinding elfBytes`), every `CpiPolicyAgave`
    `LoaderLinkedTrace` keeps `pdPerc` permanently frozen with identical ELF bytes AND refines
    `ExtendedChainTrace MAINNET_PERCOLATOR_PROG Program.dispatch`. -/
theorem mainnet_frozen_percolator_loaderLinkedTrace_refines
    {pdPerc pdOrac pdAmm pdRew : Pubkey}
    {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {elfBytes : ByteArray} {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : LoaderLinkedTrace MAINNET_PERCOLATOR_PROG pdPerc execOfBytes
             ConcreteIsOffCurvePda (fun k => k = MAINNET_VAULT_PDA)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hPd0 : c0.accts pdPerc = some a0)
    (hAllFrozen : mainnetAllProgramsFrozen c0 pdPerc pdOrac pdAmm pdRew)
    (hHolds0 : programDataHoldsElf elfBytes a0)
    (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + elfBytes.size)
    (hExecElf : execOfBytes elfBytes = Program.dispatch) :
    (∃ aN, cN.accts pdPerc = some aN ∧ aN.isFrozenProgramData ∧
      programDataHoldsElf elfBytes aN ∧
      liveElfBytes cN pdPerc = elfBytes) ∧
    ExtendedChainTrace MAINNET_PERCOLATOR_PROG Program.dispatch
      ConcreteIsOffCurvePda (fun k => k = MAINNET_VAULT_PDA)
      allowedSigners mainnetAllowedInboundPdas c0 cN := by
  rcases hAllFrozen.1 with ⟨aF, hPdF, hFrzF⟩
  rw [hPd0] at hPdF; cases hPdF
  exact frozen_loaderLinkedTrace_certified_elf_refines
    (binding := mainnetPercolatorBinding elfBytes)
    hTr hPd0 hFrzF hHolds0 hExactSize hExecElf

/-- One-liner W4 invariant lift: any `ExtendedChainTrace` invariant for `Program.dispatch`
    lifts directly to frozen `LoaderLinkedTrace` executions under `mainnetAllProgramsFrozen`. -/
theorem mainnet_frozen_percolator_preserves_of_extended
    {pdPerc pdOrac pdAmm pdRew : Pubkey}
    {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {elfBytes : ByteArray} {allowedSigners : Pubkey → Prop}
    {Inv : Chain → Prop} {c0 cN : Chain} {a0 : ChainAcct}
    (hExtPres : ∀ c0' cN',
      ExtendedChainTrace MAINNET_PERCOLATOR_PROG Program.dispatch
        ConcreteIsOffCurvePda (fun k => k = MAINNET_VAULT_PDA)
        allowedSigners mainnetAllowedInboundPdas c0' cN' → Inv c0' → Inv cN')
    (hTr : LoaderLinkedTrace MAINNET_PERCOLATOR_PROG pdPerc execOfBytes
             ConcreteIsOffCurvePda (fun k => k = MAINNET_VAULT_PDA)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hPd0 : c0.accts pdPerc = some a0)
    (hAllFrozen : mainnetAllProgramsFrozen c0 pdPerc pdOrac pdAmm pdRew)
    (hHolds0 : programDataHoldsElf elfBytes a0)
    (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + elfBytes.size)
    (hExecElf : execOfBytes elfBytes = Program.dispatch)
    (hInv0 : Inv c0) :
    Inv cN :=
  hExtPres c0 cN
    (mainnet_frozen_percolator_loaderLinkedTrace_refines hTr hPd0 hAllFrozen hHolds0 hExactSize hExecElf).2
    hInv0

end Percolator.Verify.MainnetFacts
