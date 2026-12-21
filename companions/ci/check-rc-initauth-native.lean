/- CI (M4b, RiskController InitRisk authority): EXECUTE `handleInit` natively up to the authority decision. The accounts are serialised
   into a loader input as in ci/check-launcher-identity-native.lean, the handler runs on the interpreter (SHA-256 modelled natively), and
   the program's error code is read. The authority check sits after the Core dex / market checks and BEFORE the rcPda check, so
   with a junk rcPda: 1039 = refused by the authority rule, 1022 (`badPda`) = the rule PASSED and the handler went on to the next check.
   Cases (S*: the payer's key is right but it did not sign, `require isSigner payer` at the top of handleInit; RcAuthNoPayerSigner): wallet-fee market (payer == rewardRecipient) with and without an 8th account; a stranger; a record vouching for the payer
   (PDA ["lspl", record, bump] under the record's owner == the market's rewardRecipient, size 272, magic "PLMR", market, creator); every
   broken field; the FORGED record (right market and creator, recipient not its PDA: needs a program of the forger's own); a zero recipient.
   Run: `lake env lean --run ci/check-rc-initauth-native.lean` (exit 1 on any failure). Mutants: make-variants-rc-initauth.sh writes
   Companions/Variants/RcAuth*.lean; ci/check-rc-initauth-mutants.sh swaps the module name and expects this file to FAIL on each. -/
import LeanSVM
import Std.Data.HashMap
import Companions.RiskController
open LeanSVM LeanSVM.Input Companions.RiskController

namespace RcInitAuthNative

structure Acc where
  key : List UInt8
  owner : List UInt8
  signer : Bool := false
  writable : Bool := false
  exec : Bool := false
  dlen : Nat := 0
  patches : List (Nat × List UInt8) := []

def u32le (v : UInt32) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
def u64le (v : UInt64) : List UInt8 := (List.range 8).map fun i => (v >>> (8 * i).toUInt64).toUInt8
def keyOf (f : UInt8) : List UInt8 := List.replicate 32 f

def put (m : Std.HashMap UInt64 UInt8) (addr : UInt64) (bs : List UInt8) : Std.HashMap UInt64 UInt8 :=
  (bs.zipIdx).foldl (fun m (b, i) => m.insert (addr + i.toUInt64) b) m

def stride (dlen : Nat) : Nat := (dlen + 10343) / 8 * 8

def build (accs : List Acc) (ix : List UInt8) (progKey : List UInt8) (slot : UInt64) : SvmState := Id.run do
  let mut m : Std.HashMap UInt64 UInt8 := {}
  let mut cur := ACC_MEM_LO + 8
  m := put m ACC_MEM_LO (u64le accs.length.toUInt64)
  for a in accs do
    m := put m cur [0xFF, if a.signer then 1 else 0, if a.writable then 1 else 0, if a.exec then 1 else 0]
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

/-- Run `handleInit`: the program's error code (0 on success). -/
def exec (accs : List Acc) (ix : List UInt8) : UInt64 :=
  match handleInit ACC_MEM_LO (build accs ix kPROG 1000) with
  | .ok _ _ => 0
  | .err c _ => c
where kPROG : List UInt8 := keyOf 0xAA

def kPROG : List UInt8 := keyOf 0xAA
def kCfg : List UInt8 := keyOf 0x11
def kPayer : List UInt8 := keyOf 0x21
def kPerc : List UInt8 := keyOf 0x44
def kDex : List UInt8 := keyOf 0x55
def kMkt : List UInt8 := keyOf 0x33
def kLp : List UInt8 := keyOf 0x66
def kPda : List UInt8 := keyOf 0x77
def kRec : List UInt8 := keyOf 0x88
def kLau : List UInt8 := keyOf 0xBB      -- the record's owner program (the Launcher, or any P')
def kForger : List UInt8 := keyOf 0xCC   -- a forger's program
def kOther : List UInt8 := keyOf 0x99
def kCreator : List UInt8 := keyOf 0x22  -- a creator wallet other than the payer
def honestBump : UInt8 := 254

def pda (tag : UInt32) (key : List UInt8) (bump : UInt8) (prog : List UInt8) : List UInt8 :=
  Sha256.hash (u32le tag ++ key ++ [bump] ++ prog ++ "ProgramDerivedAddress".toUTF8.toList)
def splitPda (rec : List UInt8) (bump : UInt8) (prog : List UInt8) : List UInt8 := pda TAG_SPLIT rec bump prog

def mktAcc (recipient : List UInt8) : Acc :=
  { key := kMkt, owner := kPerc, dlen := Percolator.Market.size.toNat,
    patches := [(0, u32le Percolator.MAGIC_MARKET), (Percolator.Market.dexOff.toNat, kDex),
      (Percolator.Market.oracleAuthOff.toNat, kOther), (Percolator.Market.rewardRecipientOff.toNat, recipient)] }

/-- What is wrong with the 8th account. -/
inductive Brk | none | magic | short | long | market | creator | bump | owner
  deriving BEq

/-- A record that vouches for `payer` on the market whose recipient is `splitPda kRec honestBump kLau`, with one thing broken. -/
def recAcc (b : Brk) : Acc :=
  { key := kRec, owner := if b == .owner then kForger else kLau,
    dlen := if b == .short then 271 else if b == .long then 273 else 272,
    patches := [(0, u32le (if b == .magic then 0x524D4C51 else 0x524D4C50)), (4, [if b == .bump then honestBump - 1 else honestBump]),
      (40, if b == .market then kOther else kMkt), (72, if b == .creator then kCreator else kPayer)] }

def base (recipient : List UInt8) (rec : Option Acc) (payerSigns : Bool := true) : List Acc :=
  [{ key := kCfg, owner := kPROG, signer := true, writable := true, dlen := CfgOff.sizeA.toNat },
   { key := kPayer, owner := keyOf 0, signer := payerSigns },
   { key := kPerc, owner := keyOf 0, exec := true },
   { key := kDex, owner := kPerc, writable := true, dlen := Percolator.Dex.size.toNat, patches := [(0, u32le Percolator.MAGIC_DEX)] },
   mktAcc recipient,
   { key := kLp, owner := kPerc, writable := true },
   { key := kPda, owner := keyOf 0 }] ++ (match rec with | some r => [r] | none => [])

def ix : List UInt8 := [0, 255] ++ List.replicate 230 0

structure Case where
  name : String
  ok : Bool
  got : String
  want : String

def eq (name : String) (got want : UInt64) : Case := { name, ok := got == want, got := toString got, want := toString want }
def REFUSED : UInt64 := RErr.notAuthority   -- 1039: the authority rule refused
def PASSED : UInt64 := RErr.badPda          -- 1022: the rule passed, the junk rcPda was refused next
def goodRecipient : List UInt8 := splitPda kRec honestBump kLau

def cases : List Case :=
  [ eq "B1 payer == rewardRecipient, no 8th account: passes" (exec (base kPayer none) ix) PASSED,
    eq "B2 payer != rewardRecipient, no 8th account: refused" (exec (base kOther none) ix) REFUSED,
    eq "B3 payer == rewardRecipient, junk 8th account: passes (the 8th is not read)" (exec (base kPayer (some (recAcc .magic))) ix) PASSED,
    eq "A1 record vouches (PDA of record under its owner == recipient, creator == payer): passes" (exec (base goodRecipient (some (recAcc .none))) ix) PASSED,
    eq "A2 stranger: the record names another creator: refused" (exec (base goodRecipient (some (recAcc .creator))) ix) REFUSED,
    eq "A3 the record names another market: refused" (exec (base goodRecipient (some (recAcc .market))) ix) REFUSED,
    eq "A4 record with the wrong magic: refused" (exec (base goodRecipient (some (recAcc .magic))) ix) REFUSED,
    eq "A5 271 B record: refused" (exec (base goodRecipient (some (recAcc .short))) ix) REFUSED,
    eq "A6 273 B record: refused" (exec (base goodRecipient (some (recAcc .long))) ix) REFUSED,
    eq "A7 record.splitBump wrong (PDA not reproduced): refused" (exec (base goodRecipient (some (recAcc .bump))) ix) REFUSED,
    eq "A8 record owned by another program than the recipient's PDA was derived under: refused" (exec (base goodRecipient (some (recAcc .owner))) ix) REFUSED,
    eq "F1 FORGED record: right market, creator == payer, but the recipient is not its PDA (any owner): refused" (exec (base kOther (some (recAcc .none))) ix) REFUSED,
    eq "F2 the same forged record, recipient = the PDA of a different record key: refused" (exec (base (splitPda kOther honestBump kLau) (some (recAcc .none))) ix) REFUSED,
    eq "S1 payer KEY == rewardRecipient but the payer did not sign: refused (missingRequiredSignature, not 1039)" (exec (base kPayer none false) ix) Err.missingRequiredSignature,
    eq "S2 a record vouches for the payer's key but the payer did not sign: refused (missingRequiredSignature)" (exec (base goodRecipient (some (recAcc .none)) false) ix) Err.missingRequiredSignature,
    eq "Z1 zero recipient, no record: refused" (exec (base (List.replicate 32 0) none) ix) REFUSED,
    eq "Z2 zero recipient, honest-shaped record: refused (no PDA reproduces zero)" (exec (base (List.replicate 32 0) (some (recAcc .none))) ix) REFUSED ]

end RcInitAuthNative

def main : IO UInt32 := do
  let mut bad := 0
  for c in RcInitAuthNative.cases do
    if c.ok then IO.println s!"ok {c.name}"
    else
      IO.println s!"FAIL {c.name}: got {c.got} want {c.want}"
      bad := bad + 1
  IO.println (if bad == 0 then s!"rc initauth native check OK: {RcInitAuthNative.cases.length} cases" else s!"rc initauth native check FAILED: {bad} case(s)")
  return (if bad == 0 then 0 else 1)
