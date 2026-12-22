import Percolator.Core.Audit.WindDown
import Percolator.Core.Dispatch
import Percolator.Core.Abi.Fixtures

/-!
# Percolator.Core.Abi.WindDown

Executable `#guard` ABI cases directly exercising REAL compiled
`Percolator.Core.entrypoint` (and `serializeTx` / `commitTx`) on serialized
Solana transactions for the 3 wind-down & settlement opcodes:
- Op 16 (`IxOp.resolveMarket`): wind-down drained market → `0` + `STATUS_RESOLVED`,
  nonzero `oiLong` → `PErr.nonzeroOi`, active status → `PErr.invalidStatus`.
- Op 13 (`IxOp.clearDeadLeg`): dead-side open leg on active market → `0` + cleared leg,
  resolved market → `PErr.invalidStatus`.
- Op 17 (`IxOp.claimResolved`): flat winner on resolved market → `0` + pro-rata capital
  credit & freed leg, active market → `PErr.invalidStatus`.
-/
namespace Percolator.Core.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

abbrev wdPid : Pubkey := ⟨1, 0, 0, 0⟩
abbrev wdDexKey : Pubkey := ⟨10, 0, 0, 0⟩
abbrev wdMktKey : Pubkey := ⟨11, 0, 0, 0⟩
abbrev wdPflKey : Pubkey := ⟨12, 0, 0, 0⟩

def wdBytes (n : Nat) (ps : List (Nat × UInt8)) : ByteArray :=
  ⟨ps.foldl (fun a p => a.set! p.1 p.2) (Array.replicate n 0)⟩

/-- Solvent program-owned DEX (`vaultBalance = 10`, `totalResidual = 10`). -/
def wdDexAcct : ChainAcct :=
  ⟨wdDexKey, wdPid, 1, wdBytes 136
    [(0, 0x50), (1, 0x44), (2, 0x45), (3, 0x58), (88, 10), (112, 10)], false⟩

/-- Wind-down market with `realizedPool = 3`, `totalPosPnl = 5`, `insFronted = 2`, and zero OI. -/
def wdResolveMkt (status oiLong : UInt8) : ChainAcct :=
  ⟨wdMktKey, wdPid, 1, wdBytes 464
    [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, status),
     (8, 7), (16, 10), (176, 3), (192, 5), (208, oiLong), (360, 2)], false⟩

/-- Market fixture shared by Op 13 (`status = 0`) and Op 17 (`status = 2`). -/
def wdCrankMkt (status : UInt8) : ChainAcct :=
  ⟨wdMktKey, wdPid, 1, wdBytes 464
    [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, status),
     (8, 7), (16, 10), (80, 100), (176, 10), (192, 10), (224, 1),
     (272, 1), (280, 1), (288, 1)], false⟩

/-- Portfolio fixture with slot 0 linked to `wdMktKey`. -/
def wdCrankPfl (side raw pnl : UInt8) : ChainAcct :=
  ⟨wdPflKey, wdPid, 1, wdBytes 976
    [(0, 0x50), (1, 0x46), (2, 0x4C), (3, 0x4F), (24, 10),
     (144, 1), (145, side), (152, 7), (160, 11), (192, raw), (208, pnl)], false⟩

def wdResolveChain (status oiLong : UInt8) : Chain :=
  WitnessAuto.mkChain 1 [wdDexAcct, wdResolveMkt status oiLong]

def wdCrankChain (m p : ChainAcct) : Chain :=
  WitnessAuto.mkChain 1 [wdDexAcct, m, p]

abbrev wdClearGoodChain : Chain := wdCrankChain (wdCrankMkt STATUS_ACTIVE) (wdCrankPfl 1 1 0)
abbrev wdClearBadChain : Chain := wdCrankChain (wdCrankMkt STATUS_RESOLVED) (wdCrankPfl 1 1 0)
abbrev wdClaimGoodChain : Chain := wdCrankChain (wdCrankMkt STATUS_RESOLVED) (wdCrankPfl 0 0 4)
abbrev wdClaimBadChain : Chain := wdCrankChain (wdCrankMkt STATUS_ACTIVE) (wdCrankPfl 0 0 4)

private def runWdEntry (c : Chain) (ms : List TxAccMeta) (op : UInt8) : UInt64 × Chain :=
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms [] (opIx op) wdPid)
  (rc, if rc == 0 then commitTx c ms [] post else c)

/-! ### Op 16 (`IxOp.resolveMarket`) Real Entrypoint `#guard`s -/

-- Happy Op 16: wind-down drained market resolves with `resolvedNum = 3`, `resolvedDen = 5`, `insFronted = 0`
#guard
  let (rc, c') := runWdEntry (wdResolveChain STATUS_WINDDOWN 0) (resolveMetas wdDexKey wdMktKey) IxOp.resolveMarket
  match c'.accts wdMktKey with
  | some m =>
    let r := Market.readBytes m.data
    rc == 0 && r.status == STATUS_RESOLVED && r.resolvedNum == 3 &&
      r.resolvedDen == 5 && r.insFronted == 0
  | none => false

-- Reject Op 16: nonzero `oiLong` rejected with `PErr.nonzeroOi`
#guard
  (runWdEntry (wdResolveChain STATUS_WINDDOWN 1) (resolveMetas wdDexKey wdMktKey) IxOp.resolveMarket).1 ==
    PErr.nonzeroOi

-- Reject Op 16: active market rejected with `PErr.invalidStatus`
#guard
  (runWdEntry (wdResolveChain STATUS_ACTIVE 0) (resolveMetas wdDexKey wdMktKey) IxOp.resolveMarket).1 ==
    PErr.invalidStatus

/-! ### Op 13 (`IxOp.clearDeadLeg`) Real Entrypoint `#guard`s -/

-- Happy Op 13: dead-side open long leg cleared, `activeLegs` decremented to `0`, leg freed
#guard
  let (rc, c') := runWdEntry wdClearGoodChain (crankMetas wdDexKey wdMktKey wdPflKey) IxOp.clearDeadLeg
  match c'.accts wdMktKey, c'.accts wdPflKey with
  | some m, some p =>
    rc == 0 && (Market.readBytes m.data).activeLegs == 0 &&
      (Impl.legAt p.data 0).active == 0 && (Impl.legAt p.data 0).side == SIDE_FLAT
  | _, _ => false

-- Reject Op 13: resolved market rejected with `PErr.invalidStatus`
#guard
  (runWdEntry wdClearBadChain (crankMetas wdDexKey wdMktKey wdPflKey) IxOp.clearDeadLeg).1 ==
    PErr.invalidStatus

/-! ### Op 17 (`IxOp.claimResolved`) Real Entrypoint `#guard`s -/

-- Happy Op 17: pro-rata payout `4` credited to `pfl.capital`, `totalPosPnl` & `realizedPool` debited, leg freed
#guard
  let (rc, c') := runWdEntry wdClaimGoodChain (crankMetas wdDexKey wdMktKey wdPflKey) IxOp.claimResolved
  match c'.accts wdDexKey, c'.accts wdMktKey, c'.accts wdPflKey with
  | some d, some m, some p =>
    rc == 0 && (Dex.readBytes d.data).totalCapital == 4 &&
      (Dex.readBytes d.data).totalResidual == 6 &&
      (Market.readBytes m.data).realizedPool == 6 &&
      (Market.readBytes m.data).totalPosPnl == 6 &&
      (PortfolioHeader.readBytes p.data).capital == 4 &&
      (Impl.legAt p.data 0).active == 0
  | _, _, _ => false

-- Reject Op 17: active (non-resolved) market rejected with `PErr.invalidStatus`
#guard
  (runWdEntry wdClaimBadChain (crankMetas wdDexKey wdMktKey wdPflKey) IxOp.claimResolved).1 ==
    PErr.invalidStatus

end Percolator.Core.Abi
