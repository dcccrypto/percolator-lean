import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.DslCreateStepRun
import LeanSVM.Verify.TokenWords
import Percolator.Core.Audit.Plain
import Percolator.Core.Audit.Positions
import Percolator.Core.Program

/-!
# Core Op 0 `InitDex`

Anybody can make a dex: a place where one token is the money. The program creates the vault for that token.
Nobody has to agree, and nobody administers a dex afterwards.
Accounts: dex (writable, signs), payer (writable, signs), mint, vault (writable), token program, System program.
Data: `[0, flags]`: 1 = `allowFreeze`, 2 = the dex is closed, 3 = both.
The dex account exists already: it belongs to this program, has the size of a dex, and was never used
(its first four bytes are 0; the program then writes every byte). It signs, so
nobody else can use the account that you prepared. The vault does not exist yet: it is at the one address of
"dvlt" and the dex.

**WARNING (`allowFreeze = 1`).** The mint may have a freeze authority, as USDC has. Its holder can freeze the vault at
any time. Then nobody can move any money of this dex, and nothing in this program can undo it. With `allowFreeze = 0`
the program takes only a mint that nobody can freeze. The dex keeps the choice, so read it before you deposit.

**A closed dex** (`reserved = 1`, for good). In it a new portfolio needs the signature of the dex's own key (Op 5). If
that key is an address of a program, only this program decides who may hold a position there. Everything else is as in
every dex: whoever has a portfolio needs nobody's leave to pay in, close or take money out.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.InitDex
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Impl

svm_call Call accounts InitDexAcc entry Core.program opcode IxOp.initDex records dex : Rec.Dex

/-- What the address of the vault is made of. -/
def vaultSeeds (dex : Pubkey) : List UInt8 := u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes dex

def Call.flags (d : Call) : UInt8 := byteArrayRead d.ix 1
def Call.allowFreeze (d : Call) : UInt8 := d.flags &&& 1

/-- The money of a dex: an initialised mint of the classic SPL Token program that is there (it has lamports), and not
the mint of wrapped SOL. Token-2022 and wrapped SOL are refused here, and nowhere else. Wrapped SOL must stay
refused: its balance can fall without a signature (`SyncNative`, after a rise of the rent minimum), and a vault could
then hold less than Core has recorded (`percolator-lean#409`). -/
def Money (mint : ChainAcct) (key : Pubkey) : Prop :=
  mint.lamports ≠ 0 ∧ mint.owner = splTokenProgId ∧ mint.data.size = 82 ∧ byteArrayRead mint.data 45 = 1 ∧
  key ≠ nativeMintPubkey

/-- What is true of every call on Solana and that no caller chooses. -/
structure Call.OnChain (d : Call) : Prop where
  /-- Solana's rent rate is one that programs can compute with, and it never was another. -/
  usualRent : UsualRent d.c.rent
  /-- This program is not SPL Token, which is deployed at its own address. -/
  notToken : d.pid ≠ splTokenProgId
  /-- Who pays is no deployed program. A program's account belongs to a loader and pays no rent for anybody; that its
  key signs for it without paying is left out. -/
  payerNoProgram : d.payer.old.executable = false
  /-- The vault is no deployed program: to deploy one, its key signs, and a derived address has no key. -/
  vaultNoProgram : d.vault.old.executable = false
  /-- The vault did not sign: its address has no key, and only this program can sign for it. -/
  vaultNoKey : d.vault.key ∉ d.sg

def Call.Allowed (d : Call) : Prop :=
  d.metas.length = InitDexAcc.count ∧ d.Distinct ∧ d.ix.size = 2 ∧
  -- the dex account signs; it is this program's, of the right size, never used (its first four bytes are 0)
  d.dex.writable ∧ d.dex.signed ∧ IsRecord d.dex.old d.pid Rec.Dex.size 0 ∧
  -- the payer can give the vault its rent
  d.payer.writable ∧ d.payer.signed ∧ CanPay d.payer (missing d.c.rent d.vault 165) ∧
  d.token.key = splTokenProgId ∧ d.sys.key = systemProgId ∧
  Money d.mint.old d.mint.key ∧
  d.flags ≤ 3 ∧ (d.allowFreeze = 0 → NobodyCanFreeze d.mint.old) ∧
  -- nothing is at the address of the vault yet; SOL sent there before does not stand in the way
  AtCanonical (vaultSeeds d.dex.key) d.pid d.vault.key ∧ d.vault.writable ∧ Unused d.vault

/-- 1. Nothing else succeeds, whatever the chain looks like; and on Solana all of these do. -/
def Works : Prop := ∀ d : Call, (d.ok → d.Allowed) ∧ (d.OnChain → d.Allowed → d.ok)

/-- 2. The new dex, every field. The decimals are the mint's, the bump is that of the vault's one address. -/
def ExactlyThisDex : Prop := ∀ d : Call, d.ok → d.dex.OnlyDataChanges ∧
  IsRecord d.dex.new d.pid Rec.Dex.size Rec.Dex.marker ∧
  ∃ bump, CanonicalBump (vaultSeeds d.dex.key) d.pid d.vault.key bump ∧
    d.dex.after = { Rec.Dex.readBytes ByteArray.empty with
      vaultBump := bump, decimals := byteArrayRead d.mint.old.data 44, allowFreeze := d.allowFreeze
      reserved := if 2 ≤ d.flags then 1 else 0
      quoteMint := d.mint.key, vaultPda := d.vault.key, nextMarketId := 1 }

/-- 3. The vault is a new token account of the mint, and these are all of its bytes: it is empty, its owner is its own
    address (so only this program can sign for it), and it has no delegate and no close authority. The payer paid what
    was missing for its rent. This speaks of the chain right after the instruction (a payer who gave the last lamport
    is still there), and the vault is still so when the transaction ends. -/
def ExactlyAnEmptyVault : Prop := ∀ d : Call, d.ok →
  CreatedToken d.c d.committed d.payer.key d.vault.key d.mint.key d.vault.key ∧ d.vault.new = d.vault.committed ∧
  -- it is not a wrapped SOL account
  d.vault.new.splIsNative = 0

/-- 4. No other account changes, and the only programs called are the System program and SPL Token. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok → d.OnlyChanges [d.dex.key, d.payer.key, d.vault.key] ∧
  (∀ call ∈ d.calls, call.programIs systemProgId ∨ call.programIs splTokenProgId)

/-- 5. What is true in a dex stays true, in every dex. -/
def KeepsSane : Prop := ∀ d : Call, d.ok → ∀ dex, Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex

/-- A dex that no market or portfolio names yet is sane, and its vault covers it: it owes nothing.
    That over every history nothing names a dex before it exists is to be proved in History. -/
def StartsBacked : Prop := ∀ d : Call, d.ok →
  (∀ k, ¬ MarketOf d.c d.pid d.dex.key k ∧ ¬ PortfolioOf d.c d.pid d.dex.key k) →
  Positions.Sane d.after d.pid d.dex.key ∧ VaultCovers d.after d.pid d.dex.key d.vault.key

/-- 6. The vault is locked from the start. -/
def VaultIsLocked : Prop := ∀ d : Call, d.ok → d.OnChain → Locked d.after d.pid d.sg d.vault.key

/-- 7. An example that must exist: a successful call. -/
def Example : Prop := ∃ d : Call, d.OnChain ∧ d.ok

def Promises : Prop := Works ∧ ExactlyThisDex ∧ ExactlyAnEmptyVault ∧ NothingElseChanges ∧ KeepsSane ∧
  StartsBacked ∧ VaultIsLocked ∧ Example

end Percolator.Core.Audit.InitDex
