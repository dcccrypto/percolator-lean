/- CI: two facts about the text of risk_controller.so's source that the theorems of Companions/PoolLockVerify.lean lean on (docs/creator-lock.md, "What is proved").
   Not theorems: this program reads the compiled definitions, from `PoolOrders.entrypoint` down through every constant it uses.
   A. Core's withdrawal (Op 7) is built in one function, `cpiWithdraw`; only `handleLpWithdraw` and `lpWithdrawClosed` call it, only `handleLpWithdraw` calls that, only `dispatch` calls `handleLpWithdraw`.
      The one other function that builds it is `cpiSeatWithdraw`: there the seat signs, not the pool (it does not use the pool's tag `TAG_RC`). No other function that calls another program writes a 7.
   C. Every function that trades a seat against the pool also calls the gate behind which nothing opens after the end (`fillPost`, which begins with `postFillGate`; op 1 calls `postFillGate` itself).
      Op 23 trades two seats with each other, and Core is told that both only close (`writeOrder .. 1 1`).
   D. The byte of `LOCK_BIT` has a name, `CfgOff.attMaxTier`: only ops 0 and `initLock` write it, only `bornLocked` and `liveTarget` read it. Whatever writes over byte 6 of anything has been read, and stands in a list; one more fails.
   B. In the 32 bytes of the lock (200 to 231 of the pool's data) only the functions of the table below can write.
   Run after `lake build Companions.PoolOrders`: `lake env lean --run ci/check-lock-doors.lean`. `DUMP=1` prints everything that it found. -/
import Lean
open Lean Meta

def main (_ : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Companions.PoolOrders }] {} 0
  let dump := (← IO.getEnv "DUMP").isSome
  let n (s : String) : Name := s.toName
  let entry := n "Companions.PoolOrders.entrypoint"
  let isOurs (c : Name) : Bool := (n "Companions").isPrefixOf c
  let val (c : Name) : Option Expr := (env.find? c).bind (·.value?)
  if (val entry).isNone then IO.eprintln s!"FAIL: no {entry}"; return 1
  -- everything of ours that the entry point uses
  let mut seen : NameSet := {}
  let mut todo := [entry]
  repeat
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      if let some v := val c then
        for d in v.getUsedConstants do if isOurs d && !seen.contains d then todo := d :: todo
  let users (c : Name) : List Name := seen.toList.filter fun f => ((val f).map (·.getUsedConstants.contains c)).getD false
  let mut bad := false
  -- helpers that Lean makes out of one definition (`_unsafe_rec`, `match_1`, `eq_1`) belong to it
  let own (f : Name) : Name := if f.isInternal then f.getPrefix else f
  let expect (what : String) (got want : List Name) : IO Bool := do
    let g := (got.map own).eraseDups
    let ok := g.all want.contains && want.all g.contains
    IO.println s!"{if ok then "ok  " else "FAIL"} {what}: {g}"; return !ok
  let rc (s : String) := n ("Companions.RiskController." ++ s)
  let w := rc "cpiWithdraw"
  bad := (← expect "who calls cpiWithdraw" (users w) [rc "handleLpWithdraw", rc "lpWithdrawClosed"]) || bad
  bad := (← expect "who calls lpWithdrawClosed" (users (rc "lpWithdrawClosed")) [rc "handleLpWithdraw"]) || bad
  bad := (← expect "who calls handleLpWithdraw" (users (rc "handleLpWithdraw")) [rc "dispatch"]) || bad
  let callers := users (n "LeanSVM.sysInvokeSignedC") ++ users (n "LeanSVM.CPI.invokeSigned") ++ users (n "LeanSVM.sysInvokeSignedCUnchecked")
  -- the stores of a function: head, base, offset, value
  let stores (f : Name) : Array (Name × Expr × Expr × Expr) := Id.run do
    let mut r := #[]
    let some v := val f | return r
    let mut stack := [v]
    repeat
      match stack with
      | [] => break
      | e :: rest =>
        stack := rest
        if e.isApp then
          let h := e.getAppFn.constName?.getD .anonymous
          let a := e.getAppArgs
          if [n "LeanSVM.storeU8", n "LeanSVM.storeU16", n "LeanSVM.storeU32", n "LeanSVM.storeU64"].contains h && a.size ≥ 3 then r := r.push (h, a[0]!, a[1]!, a[2]!)
          if h == n "LeanSVM.pubkeyCopy" && a.size ≥ 2 then r := r.push (h, a[0]!, mkConst ``Nat.zero, a[1]!)
          if h == n "LeanSVM.CPI.zeroWords" && a.size ≥ 3 then r := r.push (h, a[0]!, a[1]!, a[2]!)
        match e with
        | .app a b => stack := a :: b :: stack
        | .lam _ a b _ | .forallE _ a b _ => stack := a :: b :: stack
        | .letE _ a b c _ => stack := a :: b :: c :: stack
        | .mdata _ a | .proj _ _ a => stack := a :: stack
        | _ => pure ()
    return r
  let ctx : Core.Context := { fileName := "check-lock-doors", fileMap := default, maxHeartbeats := 0 }
  -- a closed number, whatever its width
  let num (e : Expr) : IO (Option Nat) := do
    if e.hasLooseBVars || e.hasFVar then return none
    let run : MetaM (Option Nat) := withTransparency .all do
      let t ← whnf (← inferType e)
      let some tn := t.getAppFn.constName? | return none
      let f := if tn == ``UInt8 then some ``UInt8.toNat else if tn == ``UInt16 then some ``UInt16.toNat else if tn == ``UInt32 then some ``UInt32.toNat
        else if tn == ``UInt64 then some ``UInt64.toNat else none
      let some f := f | return none
      match ← whnf (mkApp (mkConst f) e) with
      | .lit (.natVal k) => return some k
      | x => return (← evalNat x)
    try let (r, _, _) ← run.toIO ctx { env }; return r catch _ => return none
  for f in (callers.map own).eraseDups do
    let mut ops : List String := []
    for (h, _, o, v) in stores f do
      if h == n "LeanSVM.storeU8" || h == n "LeanSVM.storeU32" then
        if (← num o) == some 0 then ops := ops ++ [match ← num v with | some k => s!"{k}{if h == n "LeanSVM.storeU32" then " (u32)" else ""}" | none => "?"]
    let seat := f == n "Companions.PoolOrders.cpiSeatWithdraw"
    let pools := ((val f).map (·.getUsedConstants)).getD #[]
    let asPool := pools.contains (rc "TAG_RC") || pools.contains (rc "writeRcSeeds")
    let ok := if f == w then ops == ["7"] && asPool else if seat then ops == ["7"] && !asPool else !ops.isEmpty && !ops.contains "7" && !ops.contains "?"
    if !ok then bad := true
    IO.println s!"{if ok then "ok  " else "FAIL"} {f} calls another program; op {ops}"
  -- C
  let po (s : String) := n ("Companions.PoolOrders." ++ s)
  let uses (f c : Name) : Bool := ((val f).map (·.getUsedConstants.contains c)).getD false
  for (t, g) in [(po "cpiSeatTrade", po "fillPost"), (rc "cpiTrade", rc "postFillGate")] do
    let fs := users t
    if fs.isEmpty then IO.println s!"FAIL: nobody calls {t}"; bad := true
    for f in fs do
      let ok := uses f g
      if !ok then bad := true
      IO.println s!"{if ok then "ok  " else "FAIL"} {f} trades with {t} and calls {g}"
  bad := (← expect "who calls openEnded" (users (rc "openEnded")) [rc "postFillGate"]) || bad
  bad := (← expect "who calls cpiPairTrade" (users (po "cpiPairTrade")) [po "closeTwo"]) || bad
  if !uses (po "fillPost") (rc "postFillGate") then IO.println "FAIL: fillPost does not call postFillGate"; bad := true
  -- D
  bad := (← expect "who uses the byte of LOCK_BIT" (users (rc "CfgOff.attMaxTier")) [rc "handleInit", rc "initLock", rc "bornLocked", rc "liveTarget"]) || bad
  let mut six : List Name := []
  for f in seen.toList do
    for (h, b, o, _) in stores f do
      let (b, extra) ← if b.isAppOfArity ``HAdd.hAdd 6 then do
          match ← num (b.getArg! 5) with | some k => pure (b.getArg! 4, k) | none => pure (b, 0)
        else pure (b, 0)
      let off ← if h == n "LeanSVM.pubkeyCopy" then pure (some 0) else num o
      let len := if h == n "LeanSVM.pubkeyCopy" then 32 else if h == n "LeanSVM.storeU64" then 8 else if h == n "LeanSVM.storeU32" then 4 else if h == n "LeanSVM.storeU16" then 2 else 1
      if let some a := off then if a + extra ≤ 6 && a + extra + len > 6 then six := own f :: six; if dump then IO.println s!"  {f}: {h} over byte 6 of {b}"
  -- read one by one on 30 Dec 2026: where each of them writes. A new one has to be read as well.
  let po6 := ["cpiSeatWithdraw", "cpiSeatTrade", "cpiSeatPortfolio", "cpiPairTrade", "handleCloseUnder", "handleSettleClose", "storeTwo", "storeRange", "storeLower", "widen", "limitOf", "liveLimit", "pushNow", "settledNow", -- memory of its own
    "handleSetKey", "startAsk", "endAsk", "endForce", "noWish", "ownAlone", "forceBeside", "takeOver", "endUnder"] -- a seat's account (endForce: read on 1 Jan 2027)
  let rc6 := ["cpiWithdraw", "cpiInitPortfolio", "writeRcSeeds", "writeOrder", "zeroTradeData", "verifyPda3", -- memory of its own
    "initRecData", "handleInit", "initLock"] -- a record's account; the pool's
  bad := (← expect "who writes over byte 6 of anything" six (po6.map po ++ rc6.map rc ++ [n "Companions.PdaAccounts.canonBump", n "Companions.PdaAccounts.pdaSystemCpi"])) || bad
  -- B
  let allowed : List Name := [rc "initReportKey", rc "initLock", rc "setEnd", rc "handleInit"]
  let mut writers : List Name := []
  for f in seen.toList do
    for (h, b, o, _) in stores f do
      -- the base may carry a closed offset too: `p + 216`
      let (b, extra) ← if b.isAppOfArity ``HAdd.hAdd 6 then do
          match ← num (b.getArg! 5) with | some k => pure (b.getArg! 4, some k) | none => pure (b, none)
        else pure (b, some 0)
      let off ← if h == n "LeanSVM.pubkeyCopy" then pure (some 0) else num o
      let len := if h == n "LeanSVM.pubkeyCopy" then 32 else if h == n "LeanSVM.storeU64" then 8 else if h == n "LeanSVM.storeU32" then 4 else if h == n "LeanSVM.storeU16" then 2 else 1
      match off, extra with
      | some a, some k =>
        let at_ := a + k
        let hit := h == n "LeanSVM.CPI.zeroWords" || (at_ < 232 && at_ + len > 200)
        if hit then
          writers := own f :: writers
          if dump then IO.println s!"  {f}: {h} at {at_} (+{len}) of {b}"
      | _, _ => writers := own f :: writers; if dump then IO.println s!"  {f}: {h} at an offset that is not a number, of {b}"
  IO.println s!"writers at 200..231 of anything, or at an open offset: {writers.eraseDups}"
  for a in allowed do if !writers.contains a then IO.println s!"FAIL: {a} is not found any more"; bad := true
  let others := writers.eraseDups.filter (!allowed.contains ·)
  -- these write there into something else; each was read by hand:
  let read : List Name := [
    n "Companions.PoolOrders.noteSeat",         -- its table of accounts, on the stack of `closeSeats` and `closeTwo`
    rc "postFillGate", rc "pfgCap",             -- `sim`, the numbers of one fill, on the stack of the handler
    rc "initRecData",                           -- a record's account (InitRec, Trade), just made
    n "Companions.PoolOrders.handleCloseSeat"]  -- a seat's account, which goes
  -- other ways to write memory, which this file does not follow: none is used
  for x in ["LeanSVM.rawStoreU8", "LeanSVM.rawStoreU16", "LeanSVM.rawStoreU32", "LeanSVM.rawStoreU64", "LeanSVM.memcpy", "LeanSVM.sysMemcpy", "LeanSVM.memset", "LeanSVM.sysMemset", "LeanSVM.sysMemmove",
      "LeanSVM.addU64At", "LeanSVM.subU64At"] do
    let us := users (n x)
    if !us.isEmpty then IO.println s!"FAIL: {x} is used by {us}: follow it here"; bad := true
  for f in others do if !read.contains f then IO.println s!"FAIL: {f} writes there and is not in the list"; bad := true
  return if bad then 1 else 0
