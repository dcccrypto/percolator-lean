import Companions.PoolTaken
/-! Entry points of one handler each, and of FillTaken with a part cut out, so that a build that is refused says where. Not a program. -/
namespace Companions.PoolTakenProbe
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Companions.PdaAccounts
open Companions.RiskController hiding requireNonDup dispatch entrypoint
open Companions.PoolOrders hiding dispatch entrypoint
open Companions.PoolTaken hiding dispatch entrypoint
local notation "nonDup" => Companions.RiskController.requireNonDup
def take (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handleTake input) s
def fill (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handleFillTaken input) s
def endt (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handleEndTaken input) s
def h_noPost (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 16) Err.invalidInstructionData
  SolanaM.require (ix.len == 48) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lp       ← AccountView.nextCursor mkt
  let rcPda    ← AccountView.nextCursor lp
  let pfl      ← AccountView.nextCursor rcPda
  let seat     ← AccountView.nextCursor pfl
  let rec      ← AccountView.nextCursor seat
  let relay    ← AccountView.nextCursor rec
  let root     ← AccountView.nextCursor relay
  let set      ← AccountView.nextCursor root
  let ixs      ← AccountView.nextCursor set
  let source   ← AccountView.nextCursor ixs
  let a        ← AccountView.nextCursor source
  let b        ← AccountView.nextCursor a
  checkFillAccounts rcfg percProg dex mkt lp rcPda pfl seat rec progId
  nonDup ixs; nonDup source
  let s := AccountView.dataPtr seat
  let (now, ts) ← FeedRelay.getClock
  signedNow ix.ptr ts
  if (← takenOpen s now) == 0 then return () -- somebody was faster
  checkMade s ix.ptr now
  checkRelay mkt relay
  checkSetOf relay root set
  let q ← stackAlloc 24
  let sim ← stackAlloc 256
  readQuotes (AccountView.dataPtr set) ix.ptr a b n now q
  let cData := AccountView.dataPtr rcfg
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let tData := AccountView.dataPtr pfl
  let mid ← loadU64 cData CfgOff.marketId
  let px ← takenPx s q
  if px == 0 then
    takenOver cData s 3 (← loadU64 q 0) 0
    return ()
  if (← stillDoes mData s tData mid) == 0 then
    takenOver cData s 3 (← loadU64 q 0) 0
    return ()
  let flags := (← loadU64 s TkOff.flags) &&& 3
  let buys := (flags &&& 1) != 0
  clearDeadPool percProg mkt lp mid
  let rData := AccountView.dataPtr rec
  let exitQ ← fillPre cData mData lpData tData rData sim (← loadU64 s TkOff.qty) flags now
  let qty ← loadU64 sim Sim.qty
  let seq ← loadU64 s TkOff.seq
  takenOver cData s 2 px qty
  cpiSeatTrade percProg dex mkt pfl seat lp rcPda buys ((flags >>> 1) &&& 1).toUInt8 qty px (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump)
  storeU8  rData RecOff.isLong (← loadU8 sim Sim.recL)
  storeU64 rData RecOff.mag (← loadU64 sim Sim.recM)
  endIfFlat s tData mid
  log64 EVT_ORDER seq px qty exitQ
def noPost (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (h_noPost input) s
def h_noCpi (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 16) Err.invalidInstructionData
  SolanaM.require (ix.len == 48) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lp       ← AccountView.nextCursor mkt
  let rcPda    ← AccountView.nextCursor lp
  let pfl      ← AccountView.nextCursor rcPda
  let seat     ← AccountView.nextCursor pfl
  let rec      ← AccountView.nextCursor seat
  let relay    ← AccountView.nextCursor rec
  let root     ← AccountView.nextCursor relay
  let set      ← AccountView.nextCursor root
  let ixs      ← AccountView.nextCursor set
  let source   ← AccountView.nextCursor ixs
  let a        ← AccountView.nextCursor source
  let b        ← AccountView.nextCursor a
  checkFillAccounts rcfg percProg dex mkt lp rcPda pfl seat rec progId
  nonDup ixs; nonDup source
  let s := AccountView.dataPtr seat
  let (now, ts) ← FeedRelay.getClock
  signedNow ix.ptr ts
  if (← takenOpen s now) == 0 then return () -- somebody was faster
  checkMade s ix.ptr now
  checkRelay mkt relay
  checkSetOf relay root set
  let q ← stackAlloc 24
  let sim ← stackAlloc 256
  readQuotes (AccountView.dataPtr set) ix.ptr a b n now q
  let cData := AccountView.dataPtr rcfg
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let tData := AccountView.dataPtr pfl
  let mid ← loadU64 cData CfgOff.marketId
  let px ← takenPx s q
  if px == 0 then
    takenOver cData s 3 (← loadU64 q 0) 0
    return ()
  if (← stillDoes mData s tData mid) == 0 then
    takenOver cData s 3 (← loadU64 q 0) 0
    return ()
  let flags := (← loadU64 s TkOff.flags) &&& 3
  let buys := (flags &&& 1) != 0
  clearDeadPool percProg mkt lp mid
  let rData := AccountView.dataPtr rec
  let exitQ ← fillPre cData mData lpData tData rData sim (← loadU64 s TkOff.qty) flags now
  let qty ← loadU64 sim Sim.qty
  let seq ← loadU64 s TkOff.seq
  takenOver cData s 2 px qty
  takenPost cData mData lpData tData sim
  storeU8  rData RecOff.isLong (← loadU8 sim Sim.recL)
  storeU64 rData RecOff.mag (← loadU64 sim Sim.recM)
  endIfFlat s tData mid
  log64 EVT_ORDER seq px qty exitQ
def noCpi (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (h_noCpi input) s
def h_noTail (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 16) Err.invalidInstructionData
  SolanaM.require (ix.len == 48) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lp       ← AccountView.nextCursor mkt
  let rcPda    ← AccountView.nextCursor lp
  let pfl      ← AccountView.nextCursor rcPda
  let seat     ← AccountView.nextCursor pfl
  let rec      ← AccountView.nextCursor seat
  let relay    ← AccountView.nextCursor rec
  let root     ← AccountView.nextCursor relay
  let set      ← AccountView.nextCursor root
  let ixs      ← AccountView.nextCursor set
  let source   ← AccountView.nextCursor ixs
  let a        ← AccountView.nextCursor source
  let b        ← AccountView.nextCursor a
  checkFillAccounts rcfg percProg dex mkt lp rcPda pfl seat rec progId
  nonDup ixs; nonDup source
  let s := AccountView.dataPtr seat
  let (now, ts) ← FeedRelay.getClock
  signedNow ix.ptr ts
  if (← takenOpen s now) == 0 then return () -- somebody was faster
  checkMade s ix.ptr now
  checkRelay mkt relay
  checkSetOf relay root set
  let q ← stackAlloc 24
  let sim ← stackAlloc 256
  readQuotes (AccountView.dataPtr set) ix.ptr a b n now q
  let cData := AccountView.dataPtr rcfg
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let tData := AccountView.dataPtr pfl
  let mid ← loadU64 cData CfgOff.marketId
  let px ← takenPx s q
  if px == 0 then
    takenOver cData s 3 (← loadU64 q 0) 0
    return ()
  if (← stillDoes mData s tData mid) == 0 then
    takenOver cData s 3 (← loadU64 q 0) 0
    return ()
  log64 1 2 3 4 5
def noTail (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (h_noTail input) s
end Companions.PoolTakenProbe
