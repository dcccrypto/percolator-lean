import Percolator.Incentives.Audit.Incentives
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Incentives.Abi.Incentives

Shared canonical fixtures (real SHA-256/Ed25519 off-curve PDAs) and executable `#guard` ABI tests
directly exercising REAL compiled `Percolator.IncentivesModule.entrypoint` + `defaultCpiHandler`
for EVERY live opcode (`0..8`) and unknown opcodes (`9`, empty ix), both positive mutations and
negative / alias rejections.
-/
namespace Percolator.Incentives.Abi

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit

/-! ### Canonical Keys & Real SHA-256/Ed25519 PDAs -/

abbrev incPid          : Pubkey := ⟨200, 0, 0, 0⟩
abbrev incCfgKey       : Pubkey := ⟨201, 0, 0, 0⟩
abbrev incVaultKey     : Pubkey := ⟨202, 0, 0, 0⟩
abbrev incReceiptKey   : Pubkey := ⟨203, 0, 0, 0⟩
abbrev incPropKey      : Pubkey := ⟨204, 0, 0, 0⟩
abbrev incMintKey      : Pubkey := ⟨205, 0, 0, 0⟩
abbrev incOwnerKey     : Pubkey := ⟨206, 0, 0, 0⟩
abbrev incDestKey      : Pubkey := ⟨207, 0, 0, 0⟩
abbrev incGovProgKey   : Pubkey := ⟨208, 0, 0, 0⟩
abbrev incGovRealmKey  : Pubkey := ⟨209, 0, 0, 0⟩
abbrev incVaultProgKey : Pubkey := ⟨210, 0, 0, 0⟩
abbrev incDestTokKey   : Pubkey := ⟨211, 0, 0, 0⟩
abbrev incPayerKey     : Pubkey := ⟨212, 0, 0, 0⟩
abbrev incAuthBump     : UInt8  := 254

abbrev incAuthKey    : Pubkey :=
  ⟨9589247210258826674, 11247419247936290663, 2279640658728088525, 13805312633585952153⟩
abbrev incTargetKey  : Pubkey :=
  ⟨5119541558898663374, 4831260500006759376, 13750376583183353708, 7218522037173712385⟩
abbrev incPoolKey    : Pubkey :=
  ⟨4264114341896943893, 3568720835361979553, 17128453129560016134, 14836221316783360083⟩
abbrev incChkKey     : Pubkey :=
  ⟨12615189462007463326, 15575272626400282608, 9671225432688128673, 8084038357917168099⟩
abbrev incAppliedKey : Pubkey :=
  ⟨6351257676127222367, 17200733855820005787, 2450009800361229189, 8387278894248845097⟩

/-! ### Account & Instruction Builders -/

def mkFreshAcct (key owner : Pubkey) (size : Nat) (lamports : UInt64 := 1_000_000) : ChainAcct :=
  ⟨key, owner, lamports, mkZeroBytes size, false⟩

def mkSplMintAcct (supply : UInt64 := 0) : ChainAcct :=
  ⟨incMintKey, splTokenProgId, 1_000_000,
    patchFieldList 82
      [ (0, u32ToLeBytes 1), (4, pubkeyToBytes incAuthKey),
        (36, u64ToLeBytes supply), (45, [1]) ],
    false⟩

def mkSplTokAcct (key mint owner : Pubkey) (amount : UInt64 := 0) : ChainAcct :=
  ⟨key, splTokenProgId, 1_000_000,
    patchFieldList 165
      [ (0, pubkeyToBytes mint), (32, pubkeyToBytes owner),
        (64, u64ToLeBytes amount), (108, [1]) ],
    false⟩

def mkCfgAcct (initMint ramp terminal epochLen genesis delay maxTargets : UInt64)
    (actBps pendBps pendEpoch tgtCnt pendPropId wRes : UInt64) : ChainAcct :=
  ⟨incCfgKey, incPid, 1_000_000,
    patchFieldList IncentiveConfig.size.toNat
      [ (0, u32ToLeBytes INC_CFG_MAGIC), (4, [1, incAuthBump]),
        (8, pubkeyToBytes incMintKey), (40, pubkeyToBytes incGovProgKey),
        (72, pubkeyToBytes incGovRealmKey), (104, u64ToLeBytes initMint),
        (112, u64ToLeBytes ramp), (120, u64ToLeBytes terminal),
        (128, u64ToLeBytes epochLen), (136, u64ToLeBytes genesis),
        (144, u64ToLeBytes delay), (152, u64ToLeBytes maxTargets),
        (160, u64ToLeBytes actBps), (168, u64ToLeBytes pendBps),
        (176, u64ToLeBytes pendEpoch), (184, u64ToLeBytes tgtCnt),
        (192, u64ToLeBytes pendPropId), (200, u64ToLeBytes wRes) ],
    false⟩

def mkTargetAcct (actW pendW pendEp : UInt64) : ChainAcct :=
  ⟨incTargetKey, incPid, 1_000_000,
    patchFieldList IncentiveTarget.size.toNat
      [ (0, u32ToLeBytes INC_TARGET_MAGIC), (4, [0]),
        (8, pubkeyToBytes incCfgKey), (40, pubkeyToBytes incVaultKey),
        (72, pubkeyToBytes incVaultProgKey), (104, u64ToLeBytes actW),
        (112, u64ToLeBytes pendW), (120, u64ToLeBytes pendEp) ],
    false⟩

def mkPoolAcct (epoch cap totalScore totalMinted : UInt64) : ChainAcct :=
  ⟨incPoolKey, incPid, 1_000_000,
    patchFieldList EpochPool.size.toNat
      [ (0, u32ToLeBytes INC_POOL_MAGIC), (8, pubkeyToBytes incCfgKey),
        (40, u64ToLeBytes epoch), (48, u64ToLeBytes cap),
        (56, u64ToLeBytes totalScore), (64, u64ToLeBytes totalMinted),
        (72, pubkeyToBytes incTargetKey) ],
    false⟩

def mkChkAcct (claimed : UInt8) (lastEpoch counted score : UInt64) : ChainAcct :=
  ⟨incChkKey, incPid, 1_000_000,
    patchFieldList ReceiptCheckpoint.size.toNat
      [ (0, u32ToLeBytes INC_CHK_MAGIC), (4, [claimed]),
        (8, pubkeyToBytes incCfgKey), (40, pubkeyToBytes incTargetKey),
        (72, pubkeyToBytes incReceiptKey), (104, pubkeyToBytes incOwnerKey),
        (136, u64ToLeBytes lastEpoch), (144, u64ToLeBytes counted),
        (152, u64ToLeBytes score) ],
    false⟩

def mkVaultReceiptAcct (shares pending startSlot reqSlot : UInt64) : ChainAcct :=
  ⟨incReceiptKey, incVaultProgKey, 1_000_000,
    patchFieldList 152
      [ (0, u32ToLeBytes VAULT_RECEIPT_MAGIC), (8, pubkeyToBytes incVaultKey),
        (40, pubkeyToBytes incOwnerKey), (72, u64ToLeBytes shares),
        (88, u64ToLeBytes pending), (104, u64ToLeBytes startSlot),
        (112, u64ToLeBytes reqSlot) ],
    false⟩

def mkGovPropAcct (passed actionKind targetKind : UInt8)
    (propId newVal votingEnd : UInt64) : ChainAcct :=
  ⟨incPropKey, incGovProgKey, 1_000_000,
    patchFieldList GovProposal.size.toNat
      [ (0, u32ToLeBytes GOV_PROP_MAGIC), (4, [passed, actionKind, targetKind]),
        (8, pubkeyToBytes incGovRealmKey), (40, u64ToLeBytes propId),
        (48, pubkeyToBytes incVaultKey), (80, pubkeyToBytes incVaultProgKey),
        (112, u64ToLeBytes newVal), (120, u64ToLeBytes votingEnd) ],
    false⟩

def mkAppliedAcct (applied : UInt8) (propId : UInt64) : ChainAcct :=
  ⟨incAppliedKey, incPid, 1_000_000,
    patchFieldList AppliedProposal.size.toNat
      [ (0, u32ToLeBytes INC_APPLIED_MAGIC), (4, [applied]),
        (8, pubkeyToBytes incCfgKey), (40, pubkeyToBytes incPropKey),
        (72, u64ToLeBytes propId) ],
    false⟩

def ixOp0 : ByteArray :=
  ⟨#[0] ++ (u64ToLeBytes 1_000).toArray ++ (u64ToLeBytes 100).toArray ++
    (u64ToLeBytes 10_000).toArray ++ (u64ToLeBytes 10).toArray ++
    (u64ToLeBytes 2).toArray ++ (u64ToLeBytes 16).toArray ++
    (pubkeyToBytes incGovProgKey).toArray ++ (pubkeyToBytes incGovRealmKey).toArray⟩

def ixOp1 (epoch : UInt64) : ByteArray := ⟨#[1] ++ (u64ToLeBytes epoch).toArray⟩

def ixOp5 (kind : UInt8) (lamports : UInt64) (k1 k2 : Pubkey) : ByteArray :=
  ⟨#[5, kind] ++ (u64ToLeBytes lamports).toArray ++
    (pubkeyToBytes k1).toArray ++ (pubkeyToBytes k2).toArray⟩

def runIncEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.IncentivesModule.entrypoint ACC_MEM_LO (serializeTx c ms sg ix incPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Reusable Fixture Chains & Metas -/

def cfgStd : ChainAcct := mkCfgAcct 1_000 100 10_000 10 100 2 16 10_000 0 0 1 0 5_000
def cfgPend : ChainAcct := mkCfgAcct 1_000 100 10_000 10 100 2 16 10_000 5_000 2 1 7 5_000

def cOp0 : Chain := WitnessAuto.mkChain 100
  [mkFreshAcct incCfgKey incPid IncentiveConfig.size.toNat, mkSplMintAcct]
def msOp0 : List TxAccMeta := [⟨incCfgKey, true⟩, ⟨incMintKey, false⟩, ⟨splTokenProgId, false⟩]

def cOp1 : Chain := WitnessAuto.mkChain 105
  [cfgStd, mkTargetAcct 5_000 0 0, mkFreshAcct incPoolKey incPid EpochPool.size.toNat]
def msOp1 : List TxAccMeta := [⟨incCfgKey, false⟩, ⟨incTargetKey, false⟩, ⟨incPoolKey, true⟩]

def cOp2 : Chain := WitnessAuto.mkChain 110
  [cfgStd, mkTargetAcct 5_000 0 0, mkPoolAcct 0 500 0 0,
   mkFreshAcct incChkKey incPid ReceiptCheckpoint.size.toNat,
   mkVaultReceiptAcct 1_000 0 100 0]
def msOp2 : List TxAccMeta :=
  [⟨incCfgKey, false⟩, ⟨incTargetKey, false⟩, ⟨incPoolKey, true⟩,
   ⟨incChkKey, true⟩, ⟨incReceiptKey, false⟩, ⟨incOwnerKey, false⟩]

def cOp3 : Chain := WitnessAuto.mkChain 120
  [cfgStd, mkPoolAcct 0 500 1_000 0, mkChkAcct 0 0 110 500,
   mkSplMintAcct 0, mkSplTokAcct incDestTokKey incMintKey incOwnerKey 0]
def msOp3 : List TxAccMeta :=
  [⟨incCfgKey, false⟩, ⟨incPoolKey, true⟩, ⟨incChkKey, true⟩, ⟨incOwnerKey, false⟩,
   ⟨incMintKey, true⟩, ⟨incDestTokKey, true⟩, ⟨incAuthKey, false⟩, ⟨splTokenProgId, false⟩]

def cOp4Good : Chain := WitnessAuto.mkChain 105
  [cfgStd, mkGovPropAcct 1 2 0 7 5_000 100,
   mkFreshAcct incAppliedKey incPid AppliedProposal.size.toNat, mkTargetAcct 5_000 0 0]
def cOp4Veto : Chain := WitnessAuto.mkChain 105
  [cfgStd, mkGovPropAcct 2 2 0 7 5_000 100,
   mkFreshAcct incAppliedKey incPid AppliedProposal.size.toNat, mkTargetAcct 5_000 0 0]
def msOp4 : List TxAccMeta :=
  [⟨incCfgKey, true⟩, ⟨incPropKey, false⟩, ⟨incAppliedKey, true⟩, ⟨incTargetKey, true⟩]

def cOp5 : Chain := WitnessAuto.mkChain 105
  [⟨incPayerKey, systemProgId, 5_000_000, ByteArray.empty, false⟩]
def msOp5 : List TxAccMeta :=
  [⟨incPayerKey, true⟩, ⟨incAppliedKey, true⟩, ⟨systemProgId, false⟩]
def ixOp5Good : ByteArray := ixOp5 2 1_000_000 incCfgKey incPropKey
def ixOp5Bad : ByteArray := ixOp5 4 1_000_000 incCfgKey incPropKey

def cOp6 : Chain := WitnessAuto.mkChain 120
  [cfgStd, mkChkAcct 1 0 110 500, ⟨incDestKey, systemProgId, 500_000, ByteArray.empty, false⟩]
def msOp6 : List TxAccMeta :=
  [⟨incCfgKey, false⟩, ⟨incChkKey, true⟩, ⟨incOwnerKey, false⟩, ⟨incDestKey, true⟩]
def msOp6Alias : List TxAccMeta :=
  [⟨incCfgKey, false⟩, ⟨incChkKey, true⟩, ⟨incOwnerKey, false⟩, ⟨incChkKey, true⟩]

def cOp7Good : Chain := WitnessAuto.mkChain 140
  [cfgStd, mkGovPropAcct 1 2 0 7 5_000 100, mkAppliedAcct 1 7,
   ⟨incDestKey, systemProgId, 500_000, ByteArray.empty, false⟩]
def cOp7Early : Chain := WitnessAuto.mkChain 120
  [cfgStd, mkGovPropAcct 1 2 0 7 5_000 100, mkAppliedAcct 1 7,
   ⟨incDestKey, systemProgId, 500_000, ByteArray.empty, false⟩]
def msOp7 : List TxAccMeta :=
  [⟨incCfgKey, false⟩, ⟨incPropKey, false⟩, ⟨incAppliedKey, true⟩, ⟨incDestKey, true⟩]
def msOp7Alias : List TxAccMeta :=
  [⟨incCfgKey, false⟩, ⟨incPropKey, false⟩, ⟨incAppliedKey, true⟩, ⟨incAppliedKey, true⟩]

def cOp8Good : Chain := WitnessAuto.mkChain 105
  [cfgPend, mkGovPropAcct 2 2 0 7 5_000 100, mkTargetAcct 5_000 0 0]
def cOp8Bad : Chain := WitnessAuto.mkChain 105
  [cfgPend, mkGovPropAcct 1 2 0 7 5_000 100, mkTargetAcct 5_000 0 0]
def msOp8 : List TxAccMeta := [⟨incCfgKey, true⟩, ⟨incPropKey, false⟩, ⟨incTargetKey, true⟩]

/-! ### Executable Real-Entrypoint `#guard` Tests (Every Live Opcode `0..8` + Unknown) -/

-- Op 0: positive + unsigned reject
#guard let (rc, c') := runIncEntry cOp0 msOp0 [incCfgKey] ixOp0
  rc == 0 && (cfgOf c' incCfgKey).magic == INC_CFG_MAGIC && (cfgOf c' incCfgKey).mint == incMintKey
#guard (runIncEntry cOp0 msOp0 [] ixOp0).1 == Err.missingRequiredSignature

-- Op 1: positive (epoch 0 cap = 1000 * 5000 / 10000 = 500) + wrong-epoch reject (slot 115 = epoch 1)
#guard let (rc, c') := runIncEntry cOp1 msOp1 [] (ixOp1 0)
  rc == 0 && (poolOf c' incPoolKey).epochMintCap == 500 && (poolOf c' incPoolKey).totalMinted == 0
#guard (runIncEntry { cOp1 with slot := 115 } msOp1 [] (ixOp1 0)).1 == IErr.epochNotOpen
#guard (runIncEntry cOp1 msOp1 [] (ixOp1 1)).1 == GErr.pdaMismatch

-- Op 2: positive (1000 shares * 10 slots / 10 = 1000 score) + unsigned reject
#guard let (rc, c') := runIncEntry cOp2 msOp2 [incOwnerKey] ⟨#[2, 0]⟩
  rc == 0 && (poolOf c' incPoolKey).totalScore == 1_000 && (chkOf c' incChkKey).epochScore == 1_000
#guard (runIncEntry cOp2 msOp2 [] ⟨#[2, 0]⟩).1 == Err.missingRequiredSignature

-- Op 3: positive SPL MintTo CPI (500/1000 * 500 = 250) + unsigned reject
#guard let (rc, c') := runIncEntry cOp3 msOp3 [incOwnerKey] ⟨#[3]⟩
  rc == 0 && (chkOf c' incChkKey).hasClaimed == 1 && (poolOf c' incPoolKey).totalMinted == 250 &&
    splMintSupply (c'.acctOrEmpty incMintKey) == 250 &&
    (c'.acctOrEmpty incDestTokKey).splAmount == 250
#guard (runIncEntry cOp3 msOp3 [] ⟨#[3]⟩).1 == Err.missingRequiredSignature

-- Op 4: positive (schedules pendingMintBps=5000 at epoch 2) + vetoed reject
#guard let (rc, c') := runIncEntry cOp4Good msOp4 [] ⟨#[4]⟩
  rc == 0 && (appOf c' incAppliedKey).applied == 1 &&
    (cfgOf c' incCfgKey).pendingMintActivateEpoch == 2
#guard (runIncEntry cOp4Veto msOp4 [] ⟨#[4]⟩).1 == IErr.notPassed

-- Op 5: positive funded System CPI (Transfer + Allocate + Assign AppliedProposal PDA) + unsigned + bad kind rejects
#guard let (rc, c') := runIncEntry cOp5 msOp5 [incPayerKey] ixOp5Good
  rc == 0 && (c'.acctOrEmpty incPayerKey).lamports == 4_000_000 &&
    (c'.acctOrEmpty incAppliedKey).lamports == 1_000_000 &&
    (c'.acctOrEmpty incAppliedKey).owner == incPid &&
    (c'.acctOrEmpty incAppliedKey).data.size == AppliedProposal.size.toNat
#guard (runIncEntry cOp5 msOp5 [] ixOp5Good).1 != 0
#guard (runIncEntry cOp5 msOp5 [incPayerKey] ixOp5Bad).1 == IErr.badParams

-- Op 6: positive drain + unsigned reject + chk=dest alias reject
#guard let (rc, c') := runIncEntry cOp6 msOp6 [incOwnerKey] ⟨#[6, 0]⟩
  rc == 0 && (c'.accts incChkKey).isNone && (c'.acctOrEmpty incDestKey).lamports == 1_500_000
#guard (runIncEntry cOp6 msOp6 [] ⟨#[6, 0]⟩).1 == Err.missingRequiredSignature
#guard (runIncEntry cOp6 msOp6Alias [incOwnerKey] ⟨#[6, 0]⟩).1 == IErr.badParams

-- Op 7: positive post-deadline drain + premature reject + applied=dest alias reject
#guard let (rc, c') := runIncEntry cOp7Good msOp7 [] ⟨#[7]⟩
  rc == 0 && (c'.accts incAppliedKey).isNone && (c'.acctOrEmpty incDestKey).lamports == 1_500_000
#guard (runIncEntry cOp7Early msOp7 [] ⟨#[7]⟩).1 == IErr.badParams
#guard (runIncEntry cOp7Good msOp7Alias [] ⟨#[7]⟩).1 == IErr.badParams

-- Op 8: positive veto cancel + unvetoed reject
#guard let (rc, c') := runIncEntry cOp8Good msOp8 [] ⟨#[8]⟩
  rc == 0 && (cfgOf c' incCfgKey).pendingMintActivateEpoch == 0 &&
    (cfgOf c' incCfgKey).pendingMintBps == 0
#guard (runIncEntry cOp8Bad msOp8 [] ⟨#[8]⟩).1 == IErr.notPassed

-- Unknown opcodes: op 9 and empty ix
#guard (runIncEntry cOp0 msOp0 [] ⟨#[9]⟩).1 == IErr.badOp
#guard (runIncEntry cOp0 msOp0 [] ⟨#[]⟩).1 == Err.invalidInstructionData

end Percolator.Incentives.Abi
