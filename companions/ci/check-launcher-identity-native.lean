/- CI (council note "CI has no launcher identity mutant step"): EXECUTE the launcher's market-identity code natively.
   `marketBound` / `instanceBound` / `oracleAuthBound` (Op 9 `handleUnverifyMark`, short form `[9]`, 3 accounts) and `verifiedNow` are `SolanaM`
   programs. This file serialises a Solana loader input into an `SvmState` (as ci/check-identity-native.lean), runs the handler and reads the
   record's `verified` byte from the FINAL state. The SHA-256 syscall is modelled natively (`sysSha256` -> `Sha256.hash`), so the honest
   `oracleAuth = SHA-256(tag ‖ adapterCfg ‖ bump ‖ prog ‖ "ProgramDerivedAddress")` is computed here with the same byte layout as `pda3Eq`.
   Op 9 cases (live market, verified record, state rule KEEPS, no oracle accounts): the intact identity is refused `stillValid` and stays
   verified; each broken field (owner, size, magic, dex, marketId, oracleAuth, oracleBump) strips (ok, verified = 0). Both oracle classes.
   `verifiedNow` cases (wrapper handler): an identity mismatch gives `false` with no oracle read (distinct code 7000, no revert); the intact
   identity passes it and is refused at the junk oracle accounts (913, `badAdapter` / `badRelay`; r13: pinned, was "not 7000").
   Run: `lake env lean --run ci/check-launcher-identity-native.lean` (exit 1 on any failure). Mutants: ci/check-identity-mutants.sh replaces
   `Companions.Launcher` with `Companions.Variants.<V>` (IdNoOwner IdGoneReverts IdNoDex IdNoMarketId IdNoAuth VnNoIdentity). -/
import LeanSVM
import Std.Data.HashMap
import Companions.Launcher
open LeanSVM LeanSVM.Input Companions.Launcher

namespace LauncherIdentityNative

structure Acc where
  key : List UInt8
  owner : List UInt8
  signer : Bool := false
  writable : Bool := false
  dlen : Nat := 0
  patches : List (Nat × List UInt8) := []

def u32le (v : UInt32) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
def u64le (v : UInt64) : List UInt8 := (List.range 8).map fun i => (v >>> (8 * i).toUInt64).toUInt8
def keyOf (f : UInt8) : List UInt8 := List.replicate 32 f

def put (m : Std.HashMap UInt64 UInt8) (addr : UInt64) (bs : List UInt8) : Std.HashMap UInt64 UInt8 :=
  (bs.zipIdx).foldl (fun m (b, i) => m.insert (addr + i.toUInt64) b) m

def stride (dlen : Nat) : Nat := (dlen + 10343) / 8 * 8

/-- Address of account `i`'s data in the serialized input. -/
def dataAddr (accs : List Acc) (i : Nat) : UInt64 :=
  ACC_MEM_LO + 8 + ((accs.take i).foldl (fun s a => s + stride a.dlen) 0).toUInt64 + 88

def build (accs : List Acc) (ix : List UInt8) (progKey : List UInt8) (slot : UInt64) : SvmState := Id.run do
  let mut m : Std.HashMap UInt64 UInt8 := {}
  let mut cur := ACC_MEM_LO + 8
  m := put m ACC_MEM_LO (u64le accs.length.toUInt64)
  for a in accs do
    m := put m cur [0xFF, if a.signer then 1 else 0, if a.writable then 1 else 0, 0]
    m := put m (cur + 8) a.key
    m := put m (cur + 40) a.owner
    m := put m (cur + 72) (u64le 1000000)
    m := put m (cur + 80) (u64le a.dlen.toUInt64)
    for (off, bs) in a.patches do m := put m (cur + 88 + off.toUInt64) bs
    cur := cur + (stride a.dlen).toUInt64
  m := put m cur (u64le ix.length.toUInt64)
  m := put m (cur + 8) ix
  m := put m (cur + 8 + ix.length.toUInt64) progKey
  return { mem := fun a => m.getD a 0, slot := slot, unixTimestamp := 1700000000 }

/-- Run a handler: the program's error code (0 on success) and the byte at `(account, offset)` of the final state (the input state on error). -/
def exec (h : Ptr → SolanaM Unit) (accs : List Acc) (ix : List UInt8) (probe : Nat × Nat) : UInt64 × UInt8 :=
  let s0 := build accs ix PROG 1000
  let addr := dataAddr accs probe.1 + probe.2.toUInt64
  match h ACC_MEM_LO s0 with
  | .ok _ s => (0, s.mem addr)
  | .err c s => (c, s.mem addr)
where PROG : List UInt8 := keyOf 0xAA

-- keys
def kPROG : List UInt8 := keyOf 0xAA
def kCfg : List UInt8 := keyOf 0x11
def kRec : List UInt8 := keyOf 0x22
def kMkt : List UInt8 := keyOf 0x33
def kPerc : List UInt8 := keyOf 0x44
def kDex : List UInt8 := keyOf 0x55
def kAdpProg : List UInt8 := keyOf 0x66
def kRelProg : List UInt8 := keyOf 0x77
def kAdpCfg : List UInt8 := keyOf 0x88

def marketId : UInt64 := 4242
def honestBump : UInt8 := 254

/-- `pda3Eq`'s digest: SHA-256 (tag LE ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress"). -/
def pda (tag : UInt32) (key : List UInt8) (bump : UInt8) (prog : List UInt8) : List UInt8 :=
  Sha256.hash (u32le tag ++ key ++ [bump] ++ prog ++ "ProgramDerivedAddress".toUTF8.toList)

def tagFor (cls : UInt8) : UInt32 := if cls == 1 then Companions.FeedRelay.TAG_FRLY else Percolator.OracleAdapter.TAG_ORAC_AUTH
def progFor (cls : UInt8) : List UInt8 := if cls == 1 then kRelProg else kAdpProg

/-- What is broken in the instance. -/
inductive Brk | none | owner | size | magic | dex | marketId | auth | bump
  deriving BEq

def cfgAcc : Acc :=
  { key := kCfg, owner := kPROG, dlen := 544,
    patches := [(0, u32le 0x46434C50), (4, [10]), (8, kPerc), (40, kDex), (168, kAdpProg), (376, kRelProg)] }

def recAcc (cls : UInt8) (verified : UInt8) (b : Brk) : Acc :=
  { key := kRec, owner := kPROG, writable := true, dlen := 272,
    patches := [(0, u32le 0x524D4C50), (5, [verified]), (6, [cls]), (7, [if b == .bump then honestBump - 1 else honestBump]),
      (8, kCfg), (40, kMkt), (104, u64le marketId), (176, kAdpCfg)] }

def mktAcc (cls : UInt8) (b : Brk) : Acc :=
  { key := kMkt, owner := if b == .owner then keyOf 0x99 else kPerc,
    dlen := if b == .size then Percolator.MktOff.size.toNat + 1 else Percolator.MktOff.size.toNat,
    patches :=
      [(Percolator.MktOff.magic.toNat, u32le (if b == .magic then 0x50544B4D + 1 else Percolator.MAGIC_MARKET)),
       (Percolator.MktOff.status.toNat, [Percolator.STATUS_ACTIVE]),
       (Percolator.MktOff.marketId.toNat, u64le (if b == .marketId then marketId + 1 else marketId)),
       (Percolator.MktOff.dex.toNat, if b == .dex then keyOf 0x56 else kDex),
       (Percolator.MktOff.oracleAuth.toNat, if b == .auth then keyOf 0x5A else pda (tagFor cls) kAdpCfg honestBump (progFor cls)),
       (Percolator.MktOff.markPrice.toNat, u64le 1000000),
       (Percolator.MktOff.lastOracleSlot.toNat, u64le 990),
       (Percolator.MktOff.maxStaleness.toNat, u64le 1000),
       (Percolator.MktOff.maxMoveBps.toNat, u64le 50)] }

/-- Op 9 short form, the record's verified byte after. -/
def op9 (cls : UInt8) (b : Brk) : UInt64 × UInt8 :=
  exec handleUnverifyMark [cfgAcc, recAcc cls 1 b, mktAcc cls b] [9] (1, 5)

/-- Wrapper: `verifiedNow` on (cfg, rec, mkt, junk oracle accounts): 7000 = false, 7001 = true, else the revert code. -/
def verifiedNowH (input : Ptr) : SolanaM Unit := do
  let (_, cfg, _, progId) ← parseIxOnly input
  let mrec ← AccountView.nextCursor cfg
  let mkt  ← AccountView.nextCursor mrec
  let oc   ← AccountView.nextCursor mkt
  let f0   ← AccountView.nextCursor oc
  let r ← verifiedNow progId cfg (AccountView.dataPtr mrec) (AccountView.dataPtr mkt) oc f0 f0 false
  SolanaM.require false (if r then 7001 else 7000)

def junk (f : UInt8) : Acc := { key := keyOf f, owner := keyOf 0 }

def vn (cls : UInt8) (b : Brk) : UInt64 :=
  (exec verifiedNowH [cfgAcc, recAcc cls 1 b, mktAcc cls b, junk 0xA1, junk 0xA2] [9] (1, 5)).1

structure Case where
  name : String
  ok : Bool
  got : String
  want : String

def eq (name : String) (got want : String) : Case := { name, ok := got == want, got, want }
def show' (r : UInt64 × UInt8) : String := s!"code={r.1} verified={r.2}"
def stillValid' : UInt64 := LErr.stillValid
def intactWant : String := show' (stillValid', 1)
def stripWant : String := show' (0, 0)

def cases : List Case :=
  let ops := fun (cls : UInt8) =>
    let p := s!"class{cls} "
    [ eq (p ++ "I-intact (Op 9 refuses stillValid, stays verified)") (show' (op9 cls .none)) intactWant,
      eq (p ++ "I-owner (strips)") (show' (op9 cls .owner)) stripWant,
      eq (p ++ "I-size (strips)") (show' (op9 cls .size)) stripWant,
      eq (p ++ "I-magic (strips)") (show' (op9 cls .magic)) stripWant,
      eq (p ++ "I-dex (strips)") (show' (op9 cls .dex)) stripWant,
      eq (p ++ "I-marketId (strips)") (show' (op9 cls .marketId)) stripWant,
      eq (p ++ "I-oracleAuth (strips)") (show' (op9 cls .auth)) stripWant,
      eq (p ++ "I-bump (strips)") (show' (op9 cls .bump)) stripWant ]
  let vnc := fun (cls : UInt8) =>
    let p := s!"class{cls} "
    let notFalse := fun (nm : String) =>
      let g := vn cls .none
      -- r13 self-attack C-weak-case: pinned to 913 (`badAdapter` / `badRelay`, Launcher.lean:409/:417), the revert on the junk oracle
      -- accounts, so the intact case must pass the identity AND reach the oracle check (was: anything but 7000)
      { name := p ++ nm, ok := g == 913, got := s!"code={g}", want := "913 (passes the identity, refused at the oracle accounts)" : Case }
    [ eq (p ++ "verifiedNow dex mismatch: false, no oracle read") (toString (vn cls .dex)) "7000",
      eq (p ++ "verifiedNow marketId mismatch: false, no oracle read") (toString (vn cls .marketId)) "7000",
      eq (p ++ "verifiedNow oracleAuth mismatch: false, no oracle read") (toString (vn cls .auth)) "7000",
      notFalse "verifiedNow intact identity: reaches the oracle read" ]
  ops 0 ++ ops 1 ++ vnc 0 ++ vnc 1

end LauncherIdentityNative

def main : IO UInt32 := do
  let mut bad := 0
  for c in LauncherIdentityNative.cases do
    if c.ok then IO.println s!"ok {c.name}"
    else
      IO.println s!"FAIL {c.name}: got {c.got} want {c.want}"
      bad := bad + 1
  IO.println (if bad == 0 then s!"launcher identity native check OK: {LauncherIdentityNative.cases.length} cases" else s!"launcher identity native check FAILED: {bad} case(s)")
  return (if bad == 0 then 0 else 1)
