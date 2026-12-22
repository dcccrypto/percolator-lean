import Percolator.Verify.TypedChainComposition
import Percolator.Core.Abi.Fixtures

/-!
# Frozen PDA Fixtures for `CoreGenesisTraceExtraWitness` (`percolator-lean#229`)

Isolates the two 256-bump SHA-256 `decide +kernel` PDA uniqueness proofs (`twmTrackedWorld` and
`t22TrackedWorld`) in a small frozen fixture leaf so downstream trace-witness files compile in
seconds without re-running SHA-256 kernel evaluation.
-/

set_option autoImplicit false

namespace Percolator.Verify.CoreGenesisTraceExtraFix

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core.Abi
open Percolator.Verify.TypedChainComposition

/-! ## 1. Tracked Classic-SPL `TypedWorld` for Op 23 (`TradeWithMatcher`) Witness -/

private abbrev twmProgId : Pubkey := ⟨1, 0, 0, 0⟩

def twmTrackedDexKey : Pubkey := ⟨100, 0, 0, 0⟩
def twmTrackedVaultKey : Pubkey :=
  ⟨6873592846414701808, 11444679756400395781, 18429931388099630124, 7006415804708179368⟩
def twmVaultSeeds (bump : UInt8) : List UInt8 :=
  pda3SeedsBytes TAG_DEX_VAULT twmTrackedDexKey bump

private theorem twmVault_valid :
    pdaDerive (twmVaultSeeds 254) (pubkeyToBytes twmProgId) = pubkeyToBytes twmTrackedVaultKey ∧
    ConcreteIsOffCurvePda twmTrackedVaultKey :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private def twmBumpCheck (bump : UInt8) : Bool :=
  bump == 254 ||
    LeanSVM.Verify.createProgramAddress (twmVaultSeeds bump) twmProgId != twmTrackedVaultKey

private theorem twmBumps_checked :
    (List.range 256).all (fun n => twmBumpCheck (UInt8.ofNat n)) = true := by
  decide +kernel

def twmTrackedWorld : TypedWorld where
  progId := twmProgId
  dexKey := twmTrackedDexKey
  vaultKey := twmTrackedVaultKey
  vaultBump := 254
  allowedSigners := fun k => k ≠ twmTrackedVaultKey
  allowedInboundPdas := fun k => k ≠ twmTrackedVaultKey
  hVaultOff := twmVault_valid.2
  hVaultNotInbound := fun h => h rfl
  hVaultDerived := twmVault_valid.1
  vaultSeedDomain := fun seeds => ∃ bump, seeds = twmVaultSeeds bump
  hVaultInDomain := ⟨254, rfl⟩
  hVaultUnique := by
    rintro _ ⟨bump, rfl⟩ hDer
    have checked := List.all_eq_true.mp twmBumps_checked bump.toNat
      (List.mem_range.mpr bump.toNat_lt)
    have hKey : LeanSVM.Verify.createProgramAddress (twmVaultSeeds bump) twmProgId =
        twmTrackedVaultKey := by
      unfold LeanSVM.Verify.createProgramAddress
      rw [← pdaDerive_eq_createProgramAddressBytes, hDer, bytesToPubkey_pubkeyToBytes]
    exact congrArg twmVaultSeeds (by simpa [twmBumpCheck, hKey] using checked)
  hProgNe2022 := by decide

/-! ## 2. Tracked Classic-SPL `TypedWorld` for Token-2022 Step Witness -/

def t22TrackedDexKey : Pubkey := ⟨201, 0, 0, 0⟩
def t22TrackedVaultKey : Pubkey :=
  ⟨17878054390284113073, 11110165075604652537, 10187885817211429871, 5707845699770272641⟩
def t22VaultSeeds (bump : UInt8) : List UInt8 :=
  pda3SeedsBytes TAG_DEX_VAULT t22TrackedDexKey bump
def t22AltSeeds (bump : UInt8) : List UInt8 :=
  pda3SeedsBytes TAG_DEX_VAULT abiDexKey bump

private theorem t22Vault_valid :
    pdaDerive (t22VaultSeeds 254) (pubkeyToBytes abiVaultPid) = pubkeyToBytes t22TrackedVaultKey ∧
    ConcreteIsOffCurvePda t22TrackedVaultKey :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private def t22BumpCheck (bump : UInt8) : Bool :=
  (bump == 254 ||
    LeanSVM.Verify.createProgramAddress (t22VaultSeeds bump) abiVaultPid != t22TrackedVaultKey) &&
  (LeanSVM.Verify.createProgramAddress (t22AltSeeds bump) abiVaultPid != t22TrackedVaultKey)

private theorem t22Bumps_checked :
    (List.range 256).all (fun n => t22BumpCheck (UInt8.ofNat n)) = true := by
  decide +kernel

def t22TrackedWorld : TypedWorld where
  progId := abiVaultPid
  dexKey := t22TrackedDexKey
  vaultKey := t22TrackedVaultKey
  vaultBump := 254
  allowedSigners := fun k => k ≠ t22TrackedVaultKey
  allowedInboundPdas := fun k => k ≠ t22TrackedVaultKey
  hVaultOff := t22Vault_valid.2
  hVaultNotInbound := fun h => h rfl
  hVaultDerived := t22Vault_valid.1
  vaultSeedDomain := fun seeds =>
    (∃ bump, seeds = t22VaultSeeds bump) ∨ (∃ bump, seeds = t22AltSeeds bump)
  hVaultInDomain := Or.inl ⟨254, rfl⟩
  hVaultUnique := by
    rintro _ (⟨bump, rfl⟩ | ⟨bump, rfl⟩) hDer
    · have checked := (Bool.and_eq_true _ _).mp
        (List.all_eq_true.mp t22Bumps_checked bump.toNat (List.mem_range.mpr bump.toNat_lt))
      have hKey : LeanSVM.Verify.createProgramAddress (t22VaultSeeds bump) abiVaultPid =
          t22TrackedVaultKey := by
        unfold LeanSVM.Verify.createProgramAddress
        rw [← pdaDerive_eq_createProgramAddressBytes, hDer, bytesToPubkey_pubkeyToBytes]
      exact congrArg t22VaultSeeds (by simpa [hKey] using checked.1)
    · have checked := (Bool.and_eq_true _ _).mp
        (List.all_eq_true.mp t22Bumps_checked bump.toNat (List.mem_range.mpr bump.toNat_lt))
      have hKey : LeanSVM.Verify.createProgramAddress (t22AltSeeds bump) abiVaultPid =
          t22TrackedVaultKey := by
        unfold LeanSVM.Verify.createProgramAddress
        rw [← pdaDerive_eq_createProgramAddressBytes, hDer, bytesToPubkey_pubkeyToBytes]
      exact absurd hKey (by simpa using checked.2)
  hProgNe2022 := by decide

/-! ## 3. Chain-Congruence Helpers for Trace Witnesses -/

private theorem readAccsMem_congr {c1 c2 : Chain} :
    ∀ (pairs : List (TxAccMeta × SerializedAccSpec)) (off : Nat),
      (∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) →
      readAccsMem c1 off pairs = readAccsMem c2 off pairs
  | [], _, _ => rfl
  | (m, spec) :: rest, off, h => by
    unfold readAccsMem
    have hK : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [h (m, spec) (List.mem_cons_self ..)]
    split
    · rw [hK]
    · exact readAccsMem_congr rest _ (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem txAccSpecs_congr {c1 c2 : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    (hAcc : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    txAccSpecs c1 ms sg = txAccSpecs c2 ms sg := by
  unfold txAccSpecs
  have go : ∀ (seen : List Pubkey) (cur : List TxAccMeta),
      (∀ m ∈ cur, c1.accts m.key = c2.accts m.key) →
      txAccSpecsAux c1 ms sg seen cur = txAccSpecsAux c2 ms sg seen cur := by
    intro seen cur
    induction cur generalizing seen with
    | nil =>
      intro _
      rfl
    | cons m rest ih =>
      intro h
      unfold txAccSpecsAux
      have hK : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
        unfold Chain.acctOrEmpty
        rw [h m (List.mem_cons_self ..)]
      rw [hK, ih _ (fun x hx => h x (List.mem_cons_of_mem m hx))]
  exact go [] ms hAcc

theorem agaveTxBounds_congr {c1 c2 : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c2 ms sg ix)
    (hAcc : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    AgaveTxBounds c1 ms sg ix :=
  ⟨hB.1, fun m hm => by
    have hK : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hAcc m hm]
    rw [hK]
    exact hB.2.1 m hm,
   (txAccSpecs_congr hAcc).symm ▸ hB.2.2⟩

theorem serializeTxWithCpi_congr {c1 c2 : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (hSlot : c1.slot = c2.slot) (hEs : c1.epochStartTimestamp = c2.epochStartTimestamp)
    (hEp : c1.epoch = c2.epoch) (hLse : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch)
    (hUt : c1.unixTimestamp = c2.unixTimestamp) (hRent : c1.rent = c2.rent)
    (hAcc : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    serializeTxWithCpi c1 ms sg ix pid hCpi = serializeTxWithCpi c2 ms sg ix pid hCpi := by
  have hSpecs : txAccSpecs c1 ms sg = txAccSpecs c2 ms sg := txAccSpecs_congr hAcc
  have hMem : serializeMem c1 ms sg ix pid = serializeMem c2 ms sg ix pid := by
    funext addr
    unfold serializeMem
    rw [hSpecs]
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · exact readAccsMem_congr (ms.zip (txAccSpecs c2 ms sg)) _ fun p hp =>
            hAcc p.1 (List.of_mem_zip hp).1
        · rfl
  unfold serializeTxWithCpi serializeTx
  rw [hMem, hSpecs, hSlot, hEs, hEp, hLse, hUt, hRent]

end Percolator.Verify.CoreGenesisTraceExtraFix

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.CoreGenesisTraceExtraFix."
