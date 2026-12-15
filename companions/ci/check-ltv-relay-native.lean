/- CI (FeedRelay fix round 6, council lean-feedrelay-r6 #5 / G3): EXECUTE LongTailVault v4's `checkRelayOracle` on crafted relay cfgs.
   The relay refuses a non-Pyth or older-version cfg on every Push and Crank (RELAY_VERSION 3, `relayAcceptsType`), so a vault bound to such
   a relay would freeze. LTV v4 refuses it at InitVault: version first (1124), then the relay's own accepted-type set (1120), both right after
   the cfg magic and before the PDA chain, so they can be executed here without a real PDA. Controls: a v3 Pyth cfg passes both and stops
   later (1058 at the market binding); a cfg not owned by the root's relay program stops at the owner (1058).
   Run: `lake env lean --run ci/check-ltv-relay-native.lean` (exit 1 on any failure). Mutants: ci/check-identity-mutants.sh replaces
   `Companions.LongTailVault` with a variant's namespace (make-variants-ltv.sh GEN_ONLY=1: LtvNoRelayVer, LtvRelaySwitchboard). -/
import LeanSVM
import Std.Data.HashMap
import Companions.LongTailVault
open LeanSVM LeanSVM.Input Companions.LongTailVault

namespace LtvRelayNative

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

/-- The loader's serialized input for `accs`, instruction data `ix` and program id `progFill` (same layout as check-identity-native.lean). -/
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

/-- Accounts `[root, relayCfg, market]`: run LTV's `checkRelayOracle root relay market`. -/
def ltvRelay (input : Ptr) : SolanaM Unit := do
  let (_, root, _, _) ← parseIxOnly input
  let relay ← AccountView.nextCursor root
  let mkt ← AccountView.nextCursor relay
  checkRelayOracle (AccountView.dataPtr root) relay mkt (AccountView.dataPtr mkt)

def exec (accs : List Acc) : UInt64 :=
  match ltvRelay ACC_MEM_LO (build accs [0] 0xAA) with
  | .ok _ _ => 0
  | .err c _ => c

def RELAYPROG : UInt8 := 0x77
/-- The LTV root (304 B) naming relay program `0x77`. -/
def rootAcc : Acc := { fill := 0x11, ownerFill := 0xAA, dlen := RootOff.size.toNat, patches := [(RootOff.feedRelayProg.toNat, keyOf RELAYPROG)] }
def relayAcc (ver t mode : UInt8) (owner := RELAYPROG) : Acc :=
  { fill := 0x22, ownerFill := owner, dlen := 352, patches := [(0, u32le 0x594C5246), (4, [ver]), (5, [t]), (6, [mode])] }
def mktAcc : Acc := { fill := 0x33, ownerFill := 0x44, dlen := 8 }
def run (r : Acc) : UInt64 := exec [rootAcc, r, mktAcc]

structure Case where
  name : String
  got : UInt64
  want : UInt64

def cases : List Case :=
  [ { name := "control: a v3 Pyth mode-1 cfg passes version and type (stops at the market binding, 1058)", got := run (relayAcc 3 1 1), want := LErr.badOracle },
    { name := "control: a cfg not owned by the root's relay program stops at the owner (1058)", got := run (relayAcc 3 1 1 0x55), want := LErr.badOracle },
    { name := "v3 cfg naming Switchboard refused (1120)", got := run (relayAcc 3 3 1), want := LErr.badSource },
    { name := "v3 cfg naming Chainlink refused (1120)", got := run (relayAcc 3 2 1), want := LErr.badSource },
    { name := "v3 cfg naming Custom (type 0) refused (1120)", got := run (relayAcc 3 0 1), want := LErr.badSource },
    { name := "v2 Pyth cfg refused (1124): the relay refuses it on every Push / Crank", got := run (relayAcc 2 1 1), want := LErr.badRelayVer },
    { name := "v4 Pyth cfg refused (1124): only the relay's current version", got := run (relayAcc 4 1 1), want := LErr.badRelayVer } ]

end LtvRelayNative

def main : IO UInt32 := do
  let mut bad := 0
  for c in LtvRelayNative.cases do
    let ok := c.got == c.want
    IO.println s!"{if ok then "ok  " else "FAIL"} {c.name}: exit {c.got} (want {c.want})"
    if !ok then bad := bad + 1
  IO.println (if bad == 0 then s!"ltv relay native check OK: {LtvRelayNative.cases.length} cases" else s!"ltv relay native check FAILED: {bad} case(s)")
  return (if bad == 0 then 0 else 1)
