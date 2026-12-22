import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Verify.PromiseCoreDebitFwd
import Percolator.Verify.TypedInsCpiForward
import LeanSVM.Verify.CalleeTransfer
import LeanSVM.Verify.OpContractAuto
import LeanSVM.Verify.TxCpiFrameAuto
import LeanSVM.Verify.ExitViewAuto

/-!
Shared definitions and pre-state ledger interface for insurance/buffer and vault withdrawals (#200, #206, #228).

Provides the floor pro-rata helper (`proRata`, `fit`), the 7-account Core CPI staging lemma
(`stage`, `stage_forward`), the 7-slot Core CPI route table (`withdrawRoute`), the linked-CPI
program registry predicate (`Registered`), and the pre-state ledger predicate (`CoreLedger`).
Full positive-payout Op 2 (`Withdraw`) CPI verification and delayed/instant settlement now live
in `Percolator.Verify.PromiseInsBufWithdrawCpi` via `Query.CpiUpdate2.verify_cpi`.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseInsBufWithdrawFwd

open LeanSVM LeanSVM.Verify MathSpecs TxForward
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.OpContractAuto LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.InsuranceModule Percolator.Verify.TypedInsCpiForward
open LeanSVM.Verify.TxCpiFrameAuto (CfgEq)
open Percolator.Verify.AbstractInsuranceSpecs (peel_accs7_alloc)
open Percolator.Verify.AbstractInsuranceSpecs.Kit (CoreAccountTable)

def proRata (burn cash supply : UInt64) : UInt64 :=
  UInt64.ofNat (floorMulDiv burn.toNat cash.toNat supply.toNat)

theorem fit {burn supply : UInt64} (cash : UInt64) (le : burn ≤ supply) :
    floorMulDiv burn.toNat cash.toNat supply.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp le)) cash.toNat_lt

def stage {α : Type} (dex mkt pool dest mint vault token : AccountView) (f : Ptr → SolanaM α) : SolanaM α := do
  let tbl ← stackAlloc 56
  storeU64 tbl 0 dex
  storeU64 tbl 8 mkt
  storeU64 tbl 16 pool
  storeU64 tbl 24 dest
  storeU64 tbl 32 mint
  storeU64 tbl 40 vault
  storeU64 tbl 48 token
  f tbl

theorem stage_forward {s : SvmState} (n : Nat) (dex mkt pool dest mint vault token : AccountView)
    (room : StackRoom s (n + 57)) :
    ∃ t, StackRoom t (n + 1) ∧ MemStackOr s t (fun _ => False) ∧
      CfgEq s t ∧ CoreAccountTable t t.stackSp dex mkt pool dest mint vault token ∧
      ∀ f : Ptr → SolanaM Unit, stage dex mkt pool dest mint vault token f s = f t.stackSp t := by
  let act := stage dex mkt pool dest mint vault token (pure : Ptr → SolanaM Ptr)
  let t := SvmStep.state (act s)
  have ready : act s = .ok t.stackSp t := rfl
  have lo := room.1
  have hi := room.2
  obtain ⟨tbl, u, sp, cfg, mem, tab, tail⟩ := peel_accs7_alloc (show 56 < s.stackSp.toNat by omega) hi ready
  have eq : u = t := (SvmStep.ok.inj tail).2
  subst u
  have idx : tbl = t.stackSp := (SvmStep.ok.inj tail).1
  exact ⟨t, ⟨by omega, by omega⟩, stackOnly_of_memEqOutside mem, cfg, idx ▸ tab, fun _ => rfl⟩

/-- Single caller-to-callee route table `(callerSlot, isWritable, isSigner)` for the 7 Core CPI accounts. -/
def withdrawRoute (j : Fin 7) : Fin 10 × UInt8 × UInt8 :=
  #[(3, 1, 0), (4, 1, 0), (0, 0, 1), (5, 1, 0), (6, 0, 0), (7, 1, 0), (8, 0, 0)][j.val]

/-- The registry may include other programs on the active stack. Built-ins must be external.
    This makes the nested call policy a consequence of the stack check and the fallback. -/
structure Registered (key : Pubkey) (registry : ProgramRegistry) (fallback : VerifyCpiFullHandler)
    (who : Pubkey) (rest : List Pubkey) : Prop where
  dispatch : registry key = some Core.dispatch
  not22 : key ≠ splToken2022ProgId
  covered : ∀ k, k ∉ key :: who :: rest → registry k = none
  token : splTokenProgId ∉ key :: who :: rest
  system : systemProgId ∉ key :: who :: rest
  policy : CpiPolicyAgave key fun mem inv => (fallback mem inv).1

section Ledger

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  (b : TxSlotBundle c ms sg ix progId 10)
local notation "mk" => (4 : Fin 10)

/-- Pre-state ledger, PDA, and runtime configuration for insurance/buffer withdrawal.
    Every pool PDA, Core account, authority, balance, and classic SPL token check is stated
    directly on the pre-transaction `Chain` accounts, with no `SvmState` or marshalled callee state. -/
structure CoreLedger (stack : List Pubkey) (linked : List (List UInt8)) (amount : UInt64) : Prop where
  noReentry : b.key 9 ∉ stack
  directToken : ¬ linked.contains (pubkeyToBytes splTokenProgId)
  tokenProg : b.key 8 = splTokenProgId
  poolMax : (b.acct 0).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  tokenMax : (b.acct 8).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  poolPda : pdaDerive (insSeedBytes
    (poolTag (byteArrayRead (b.acct 0).data InsPoolOff.poolKind.toNat)) (b.key mk)
    (byteArrayReadU64 (b.acct 0).data InsPoolOff.cooldownSlots.toNat)
    (byteArrayReadU64 (b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat)
    (byteArrayRead (b.acct 0).data InsPoolOff.bump.toNat)) (pubkeyToBytes progId) = pubkeyToBytes (b.key 0)
  poolCurve : ConcreteIsOffCurvePda (b.key 0)
  poolNonzero : b.key 0 ≠ Pubkey.zero
  dexOwner : (b.acct 3).owner = b.key 9
  dexNonExec : (b.acct 3).executable = false
  dexSize : (b.acct 3).data.size = Dex.size.toNat
  dexMagic : (Dex.readBytes (b.acct 3).data).magic = MAGIC_DEX
  dexMint : (Dex.readBytes (b.acct 3).data).quoteMint = b.key 6
  dexVault : (Dex.readBytes (b.acct 3).data).vaultPda = b.key 7
  dexTotal : amount ≤ if byteArrayRead (b.acct 0).data InsPoolOff.poolKind.toNat == 0
      then (Dex.readBytes (b.acct 3).data).totalInsurance else (Dex.readBytes (b.acct 3).data).totalBuffer
  dexBalance : amount ≤ (Dex.readBytes (b.acct 3).data).vaultBalance
  mktNonExec : (b.acct 4).executable = false
  mktSize : (b.acct 4).data.size = Market.size.toNat
  mktDex : (Market.readBytes (b.acct 4).data).dex = b.key 3
  authority : (if byteArrayRead (b.acct 0).data InsPoolOff.poolKind.toNat == 0
      then (Market.readBytes (b.acct 4).data).insuranceAuth else (Market.readBytes (b.acct 4).data).bufferAuth) =
    b.key 0
  transfer : SplTransferFacts (b.acct 7) (b.acct 6) (b.acct 5) (b.key 6) (b.key 7)
      amount (Dex.readBytes (b.acct 3).data).decimals
  vaultPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 3) (Dex.readBytes (b.acct 3).data).vaultBump)
      (pubkeyToBytes (b.key 9)) = pubkeyToBytes (b.key 7)
  vaultCurve : ConcreteIsOffCurvePda (b.key 7)

end Ledger
end Percolator.Verify.PromiseInsBufWithdrawFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufWithdrawFwd."
