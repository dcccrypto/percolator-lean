import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Svm.DeclExt
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslPubkeyQuery
import Percolator.Records

/-!
# Percolator.Core.Impl.InitDex

Op 0: the dex record and its vault. The vault is a new token account of the mint at the one address of `"dvlt"` and the
dex, and it is its own authority. Accounts: dex, payer, mint, vault, token program, System program. Data:
`[0, allowFreeze]`. The sentences are in `Percolator.Core.Audit.InitDex`. Nothing dispatches to this file.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite Percolator

accounts InitDexAcc := dex, payer, mint, vault, token, sys

/-- The vault is at the address of "dvlt" and the dex. The payer pays for it, and it is its own authority. -/
@[inline] def dexVault : CreateTokenCall (Fin InitDexAcc.count) where
  address := { tag := TAG_DEX_VAULT, seed1 := .account InitDexAcc.dex, account := InitDexAcc.vault }
  payer := InitDexAcc.payer
  system := InitDexAcc.sys
  tokenProgram := InitDexAcc.token
  mint := InitDexAcc.mint
  authority := InitDexAcc.vault

/-- A dex account that was never used: this program's, of the right size, its first four bytes 0. -/
@[inline] def blankDex : AccountSpec (Fin InitDexAcc.count) :=
  { writable := true, signer := true, owner := .program, minSize := Rec.Dex.size, exactSize := some Rec.Dex.size,
    tag := some (0, 0), errTag := Err.accountAlreadyInitialized }

/-- An account of the classic SPL Token program with the size of a mint. -/
@[inline] def mintSpec : AccountSpec (Fin InitDexAcc.count) :=
  { owner := .account InitDexAcc.token, minSize := 82, exactSize := some 82 }

/-- What the instruction reads. -/
structure InitDexRead where
  ixLen : UInt64
  allowFreeze : UInt8
  decimals : UInt8
  ready : UInt8
  freezeTag : UInt32
  quoteMint : Pubkey
  vault : Pubkey

/-- Every field of a new dex. -/
@[inline] def newDex (bump : UInt8) (v : InitDexRead) : Writes :=
  Rec.Dex.init { vaultBump := bump, decimals := v.decimals, allowFreeze := v.allowFreeze &&& 1
                 reserved := if 2 <= v.allowFreeze then 1 else 0
                 quoteMint := v.quoteMint, vaultPda := v.vault, nextMarketId := 1 }

@[inline] def initDex (signer : PdaSigner (Fin InitDexAcc.count)) (_now : UInt64) :
    VerifiedHandlerN 1 (Fin InitDexAcc.count) 2 InitDexRead Unit where
  targets := fun _ => InitDexAcc.dex
  specs := [(InitDexAcc.dex, blankDex), (InitDexAcc.payer, { writable := true, signer := true }),
    (InitDexAcc.vault, { writable := true }), (InitDexAcc.mint, mintSpec)]
  distinct := []
  errAlias := Err.invalidAccountData
  read := do
    let ixLen ← Query.ixLen
    let allowFreeze ← argByteAt 1
    let decimals ← byte InitDexAcc.mint 44
    let ready ← byte InitDexAcc.mint 45
    let freezeTag ← tag InitDexAcc.mint 46
    let quoteMint ← readKey InitDexAcc.mint
    let vault ← readKey InitDexAcc.vault
    return { ixLen, allowFreeze, decimals, ready, freezeTag, quoteMint, vault }
  compute := fun v _ => do
    Scalar.require (v.ixLen == 2) Err.invalidInstructionData
    Scalar.require (v.allowFreeze <= 3) Err.invalidInstructionData
    Scalar.require (v.ready == 1) Err.invalidAccountData
    Scalar.require ((v.allowFreeze &&& 1) != 0 || v.freezeTag == 0) Err.invalidAccountData
  fields := fun _ v _ _ => newDex signer.bump v
  event := fun _ slot _ => ⟨0, slot, 0, 0, 0⟩

def initDexBody (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createAccountEntry (.token dexVault) initDex (input := input))

/-- Exactly the six accounts: any other number is refused. -/
def initDexEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly InitDexAcc.count initDexBody (input := input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``initDexEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "initDexEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] initDexEntry: insns={res.insnCount}"
  | .error err => throwError "initDexEntry does not certify: {err}"

end Percolator.Core.Impl
