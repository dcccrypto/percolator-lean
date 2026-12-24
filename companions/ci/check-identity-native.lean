/- CI (FeedRelay fix round 5, council lean-feedrelay-r5 #5, #6): EXECUTE the relay's handlers.
   The handlers are `SolanaM` programs, i.e. executable Lean functions `SvmState → SvmStep`. This file serialises a Solana input buffer into an
   `SvmState` (loader layout: account header, 10240 B realloc area, ix data, program id) and runs `handleRegisterSource`, `handleInitRelay`,
   `handlePush` and `handleCrank` on it. Every Custom (type 0, FeedRelay fix round 6: council r6 LOW; 963 at creation, 981 at use), Chainlink / Switchboard source must be refused with `notPinnable` (981) at every site, before any
   parse or write; a controlled input (type 4 = PushFeed, a Pyth cfg) shows the run reaches the guard and that Pyth is not refused as 981; a cfg of an
   earlier version is refused (cfgMismatch 968) and the current one is 3. A commented-out guard, a guard behind `if false`, a removed call or
   a stale `RELAY_VERSION` changes an exit code here, so the check fails (ci/check-identity-mutants.sh shows it on each mutant).
   Run: `lake env lean --run ci/check-identity-native.lean` (exit 1 on any failure). Mutants: the same file with `Companions.FeedRelay`
   replaced by the variant's namespace and its module imported (ci/check-identity-mutants.sh). -/
import LeanSVM
import Std.Data.HashMap
import Companions.FeedRelay
open LeanSVM Companions.FeedRelay

namespace IdentityNative

/-- An account in the serialized input: key / owner are `fill` repeated 32 times; `patches` are `(offset, bytes)` into the data. -/
structure Acc where
  fill : UInt8
  ownerFill : UInt8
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

/-- The loader's serialized input for `accs`, instruction data `ix` and program id `progFill`. -/
def build (accs : List Acc) (ix : List UInt8) (progFill : UInt8) : SvmState := Id.run do
  let mut m : Std.HashMap UInt64 UInt8 := {}
  let mut cur := ACC_MEM_LO + 8
  m := put m ACC_MEM_LO (u64le accs.length.toUInt64)
  for a in accs do
    m := put m cur [0xFF, if a.signer then 1 else 0, if a.writable then 1 else 0, 0]
    m := put m (cur + 8) (keyOf a.fill)
    m := put m (cur + 40) (keyOf a.ownerFill)
    m := put m (cur + 72) (u64le 1000000)
    m := put m (cur + 80) (u64le a.dlen.toUInt64)
    for (off, bs) in a.patches do m := put m (cur + 88 + off.toUInt64) bs
    cur := cur + (stride a.dlen).toUInt64
  m := put m cur (u64le ix.length.toUInt64)
  m := put m (cur + 8) ix
  m := put m (cur + 8 + ix.length.toUInt64) (keyOf progFill)
  return { mem := fun a => m.getD a 0, slot := 1000, unixTimestamp := 1700000000 }

/-- Run a handler on the input; the program's error code, or 0 on success. -/
def exec (h : Ptr → SolanaM Unit) (accs : List Acc) (ix : List UInt8) : UInt64 :=
  match h ACC_MEM_LO (build accs ix 0xAA) with
  | .ok _ _ => 0
  | .err c _ => c

def PROG : UInt8 := 0xAA
def notPinnable : UInt64 := 981
def badParams : UInt64 := 963
def userTerms : UInt64 := 982
def cfgMismatch : UInt64 := 968
def feedMismatch : UInt64 := 966
def frly : List UInt8 := u32le 0x594C5246   -- cfg magic "FRLY"
def frrt : List UInt8 := u32le 0x54525246   -- root magic "FRRT"

/-- Root with registrar `0x22`, no entries. -/
def rootAcc : Acc := { fill := 0x11, ownerFill := PROG, writable := true, dlen := 10048, patches := [(0, frrt), (16, keyOf 0x22)] }
def cfgAcc (ver t mode : UInt8) (writable := true) : Acc :=
  { fill := 0x11, ownerFill := PROG, writable, dlen := 352, patches := [(0, frly), (4, [ver]), (5, [t]), (6, [mode])] }

structure Case where
  name : String
  got : UInt64
  want : UInt64

def cases : List Case :=
  let reg := fun (t : UInt8) => exec handleRegisterSource
    [rootAcc, { fill := 0x22, ownerFill := 0, signer := true }, { fill := 0x33, ownerFill := 0x44 }] [5, t, 0, 0, 0]
  let init := fun (t : UInt8) => exec handleInitRelay
    [{ fill := 0x11, ownerFill := PROG, signer := true, writable := true, dlen := 352 }, { fill := 0x22, ownerFill := 0 }, { fill := 0x33, ownerFill := 0 },
     { fill := 0x44, ownerFill := 0 }, { fill := 0x55, ownerFill := 0 }, { fill := 0x66, ownerFill := 0 }] ([0, t, 0] ++ List.replicate 93 0)
  let others := [{ fill := 0x22, ownerFill := PROG, writable := true, dlen := 32 }, { fill := 0x33, ownerFill := 0 }, { fill := 0x44, ownerFill := 0 }]
  let push := fun (ver t : UInt8) => exec handlePush ({ cfgAcc ver t 0 with } :: others) [1]
  let crankAccs := fun (ver t : UInt8) => [cfgAcc ver t 1, { fill := 0x22, ownerFill := 0, writable := true }, { fill := 0x33, ownerFill := 0 },
    { fill := 0x44, ownerFill := 0 }, { fill := 0x55, ownerFill := 0 }, { fill := 0x66, ownerFill := 0 }]
  let crank := fun (ver t : UInt8) => exec handleCrank (crankAccs ver t) [3]
  [ { name := "RegisterSource Custom (type 0) refused: not a source type at all (963, before the Pyth-only guard)", got := reg 0, want := badParams },
    { name := "RegisterSource Chainlink refused (981)", got := reg 2, want := notPinnable },
    { name := "RegisterSource Switchboard refused (981)", got := reg 3, want := notPinnable },
    { name := "RegisterSource control: type 4 reaches the owner table (963)", got := reg 4, want := badParams },
    { name := "InitRelay Custom (type 0) refused: not a source type at all (963, before the Pyth-only guard)", got := init 0, want := badParams },
    { name := "InitRelay Chainlink refused (981)", got := init 2, want := notPinnable },
    { name := "InitRelay Switchboard refused (981)", got := init 3, want := notPinnable },
    { name := "InitRelay PushFeed (type 4) passes the source-type guard, refused for its terms (982)", got := init 4, want := userTerms },
    { name := "Push on a v3 cfg naming Custom (type 0) refused (981)", got := push 3 0, want := notPinnable },
    { name := "Push on a v3 cfg naming Chainlink refused (981)", got := push 3 2, want := notPinnable },
    { name := "Push on a v3 cfg naming Switchboard refused (981)", got := push 3 3, want := notPinnable },
    { name := "Push control: a v3 Pyth cfg passes the type guard (stops later at the feed key, 966)", got := push 3 1, want := feedMismatch },
    { name := "Push on a v2 cfg refused (968): RELAY_VERSION is 3", got := push 2 1, want := cfgMismatch },
    { name := "Crank on a v3 cfg naming Custom (type 0) refused (981)", got := crank 3 0, want := notPinnable },
    { name := "Crank on a v3 cfg naming Chainlink refused (981)", got := crank 3 2, want := notPinnable },
    { name := "Crank on a v3 cfg naming Switchboard refused (981)", got := crank 3 3, want := notPinnable },
    { name := "Crank on a v2 cfg refused (968)", got := crank 2 1, want := cfgMismatch } ]

end IdentityNative

def main : IO UInt32 := do
  let mut bad := 0
  for c in IdentityNative.cases do
    let ok := c.got == c.want
    IO.println s!"{if ok then "ok  " else "FAIL"} {c.name}: exit {c.got} (want {c.want})"
    if !ok then bad := bad + 1
  IO.println (if bad == 0 then s!"identity native check OK: {IdentityNative.cases.length} cases" else s!"identity native check FAILED: {bad} case(s)")
  return (if bad == 0 then 0 else 1)
