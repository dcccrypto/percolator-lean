import LeanSVM
import Percolator.Layout

/-!
# Accounts that stand at addresses of the program that owns them

A program can make such an account in ONE instruction only while the address holds no lamports, and anybody can send some there. So a
place that must not be blocked by strangers is made in steps: the rent comes by a plain transfer, then `stepToEmpty` twice (Allocate,
Assign). Each step does what is still to do, whoever did the others. One CPI per instruction (the certifier wants no more).
-/
namespace Companions.PdaAccounts

open LeanSVM
open LeanSVM.CPI
open Percolator

/-- A record that holds no lamports disappears at the end of the transaction, whatever is written into it (#392). -/
def requireFunded (a : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports a) != 0) Err.accountNotRentExempt

/-- The canonical address of `[tag, k1, k2]` must be `expect`, else `err`; returns its bump. -/
@[noinline] def canonBump (tag : UInt32) (k1 k2 progId expect : Ptr) (err : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 104
  storeU32 buf 0 tag
  let seeds := buf + 8
  storeU64 seeds 0  buf; storeU64 seeds 8  4
  storeU64 seeds 16 k1;  storeU64 seeds 24 32
  storeU64 seeds 32 k2;  storeU64 seeds 40 32
  let out := buf + 56
  let bumpPtr := buf + 88
  let rc ← tryFindProgramAddress seeds 3 progId out bumpPtr
  SolanaM.require (rc == 0) err
  SolanaM.require (← pubkeyEq out expect) err
  return (← loadU8 bumpPtr 0).toUInt64

/-- One system CPI on the address `[tag, k1, k2, bump]`, which signs: `kind` 0 = CreateAccount (`payer` pays `rent`),
    8 = Allocate(`size`), 1 = Assign(this program). Only `kind` 0 uses `payer` and `rent`. -/
@[noinline] def pdaSystemCpi (sysProg payer acc : AccountView) (tag : UInt32) (k1 k2 progId : Ptr) (bump size rent kind : UInt64) :
    SolanaM Unit := do
  let buf ← stackAlloc 328
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 240
  let signersArr ← writePdaSigner4 sbuf tag k1 k2 bump.toUInt8
  if kind == 0 then
    storeU32 data 0 0
    storeU64 data 4 rent
    storeU64 data 12 size
    pubkeyCopy (data + 20) progId
    writeMeta metas        payer 1 1
    writeMeta (metas + 16) acc   1 1
    writeAccountInfo infos        payer
    writeAccountInfo (infos + 56) acc
    writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
    let rc ← sysInvokeSignedC buf infos 2 signersArr 1
    SolanaM.require (rc == 0) rc
  else
    if kind == 8 then
      storeU32 data 0 8
      storeU64 data 4 size
    else
      storeU32 data 0 1
      pubkeyCopy (data + 4) progId
    writeMeta metas acc 1 1
    writeAccountInfo infos acc
    writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data (if kind == 8 then 12 else 36)
    let rc ← sysInvokeSignedC buf infos 1 signersArr 1
    SolanaM.require (rc == 0) rc

/-- One step towards an account of `size` zero bytes of this program at `[tag, k1, k2]`: Allocate, or then Assign, or nothing if it is
    this program's already. `acc` must be at that address, else `err`. -/
def stepToEmpty (sysProg acc : AccountView) (tag : UInt32) (k1 k2 progId : Ptr) (size err : UInt64) : SolanaM Unit := do
  let bump ← canonBump tag k1 k2 progId (AccountView.keyPtr acc) err
  if (← pubkeyEq (AccountView.ownerPtr acc) progId) then return ()
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isWritable acc) Err.invalidAccountData
  if (← AccountView.dataLen acc) == 0 then
    pdaSystemCpi sysProg acc acc tag k1 k2 progId bump size 0 8
  else
    pdaSystemCpi sysProg acc acc tag k1 k2 progId bump size 0 1

end Companions.PdaAccounts
