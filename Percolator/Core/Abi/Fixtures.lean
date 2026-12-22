import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Core.Abi.Fixtures

Shared canonical keys and serialized account fixtures (`Market`, `Portfolio`, `Dex`, SPL `Token`,
SPL `Mint`) reused across `Percolator.Core.Abi.Core`, `Percolator.Core.Proofs.Core`, and
`Percolator.Core.Proofs.Withdraw`.
-/
namespace Percolator.Core.Abi

open LeanSVM LeanSVM.Verify

abbrev abiPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev abiMktKey : Pubkey := ⟨5, 6, 7, 8⟩
abbrev abiPflKey : Pubkey := ⟨9, 10, 11, 12⟩
abbrev abiOwnerKey : Pubkey := ⟨13, 14, 15, 16⟩
abbrev abiMatcherKey : Pubkey := ⟨17, 18, 19, 20⟩
abbrev abiOtherKey : Pubkey := ⟨21, 22, 23, 24⟩

abbrev abiVaultPid : Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
abbrev abiDexKey : Pubkey :=
  ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
abbrev abiVaultKey : Pubkey :=
  ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩
abbrev abiWPflKey : Pubkey := ⟨9, 9, 9, 9⟩
abbrev abiWOwnerKey : Pubkey := ⟨7, 7, 7, 7⟩
abbrev abiWDestKey : Pubkey := ⟨8, 8, 8, 8⟩
abbrev abiWMintKey : Pubkey := ⟨6, 6, 6, 6⟩
abbrev abiWMktKey : Pubkey := ⟨10, 10, 10, 10⟩

def mkMarketAcct (status : UInt8) (lastSlot maxStale : UInt64) : ChainAcct :=
  ⟨abiMktKey, abiPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, status] ++ List.replicate 83 0 ++
    u64ToLeBytes lastSlot ++ List.replicate 16 0 ++ u64ToLeBytes maxStale ++
    List.replicate 344 0⟩⟩, false⟩

def mkPortfolioAcct (owner matcher : Pubkey) : ChainAcct :=
  ⟨abiPflKey, abiPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F] ++ List.replicate 52 0 ++
    pubkeyToBytes owner ++ List.replicate 24 0 ++ pubkeyToBytes matcher ++
    List.replicate 832 0⟩⟩, false⟩

def mkDexAcct (vBal totCap : UInt64) : ChainAcct :=
  ⟨abiDexKey, abiVaultPid, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58, 0, 255, 6, 0] ++
    pubkeyToBytes abiWMintKey ++ pubkeyToBytes abiVaultKey ++ List.replicate 16 0 ++
    u64ToLeBytes vBal ++ u64ToLeBytes totCap ++ List.replicate 32 0⟩⟩, false⟩

def mkFlatPflAcct (cap lockedMm totalIm : UInt64) : ChainAcct :=
  ⟨abiWPflKey, abiVaultPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F] ++ List.replicate 12 0 ++
    u64ToLeBytes lockedMm ++ pubkeyToBytes abiDexKey ++ pubkeyToBytes abiWOwnerKey ++
    u64ToLeBytes cap ++ u64ToLeBytes lockedMm ++ u64ToLeBytes totalIm ++
    List.replicate 864 0⟩⟩, false⟩

def mkOpenPflAcct (cap lockedMm totalIm legSlot cachedIm : UInt64) : ChainAcct :=
  ⟨abiWPflKey, abiVaultPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 1] ++ List.replicate 11 0 ++
    u64ToLeBytes lockedMm ++ pubkeyToBytes abiDexKey ++ pubkeyToBytes abiWOwnerKey ++
    u64ToLeBytes cap ++ u64ToLeBytes lockedMm ++ u64ToLeBytes totalIm ++ List.replicate 32 0 ++
    [1, 1, 0, 1] ++ List.replicate 12 0 ++ pubkeyToBytes abiWMktKey ++
    u64ToLeBytes 1_000_000 ++ u64ToLeBytes 1_000_000 ++ List.replicate 8 0 ++
    u64ToLeBytes 280_000 ++ u64ToLeBytes cachedIm ++ u64ToLeBytes legSlot ++
    u64ToLeBytes 280_000 ++ List.replicate 728 0⟩⟩, false⟩

def mkOpenMktAcct : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50] ++ List.replicate 76 0 ++
    u64ToLeBytes 1_000_000 ++ u64ToLeBytes 1 ++ List.replicate 32 0 ++
    u64ToLeBytes 5000 ++ u64ToLeBytes 2800 ++ List.replicate 64 0 ++
    u64ToLeBytes 1_000_000 ++ List.replicate 8 0 ++ u64ToLeBytes 1_000_000 ++
    List.replicate 24 0 ++ u64ToLeBytes 1_000_000 ++ List.replicate 32 0 ++
    u64ToLeBytes 100 ++ List.replicate 160 0⟩⟩, false⟩

def mkTokAcct (key owner : Pubkey) (amt : UInt64) : ChainAcct :=
  ⟨key, splTokenProgId, 1, ⟨⟨pubkeyToBytes abiWMintKey ++ pubkeyToBytes owner ++
    u64ToLeBytes amt ++ List.replicate 36 0 ++ [1] ++ List.replicate 56 0⟩⟩, false⟩

def abiMintAcct : ChainAcct :=
  ⟨abiWMintKey, splTokenProgId, 1, ⟨⟨List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0⟩⟩, false⟩

def mkDexMktAcct (status : UInt8) (ins : UInt64) : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, status] ++ List.replicate 11 0 ++
    pubkeyToBytes abiDexKey ++ List.replicate 136 0 ++ u64ToLeBytes ins ++
    List.replicate 272 0⟩⟩, false⟩

abbrev openDexAcct : ChainAcct := mkDexAcct 1_000_000 1_000_000
abbrev openPflAcct : ChainAcct := mkOpenPflAcct 300_000 280_000 500_000 1 500_000
abbrev openVaultAcct : ChainAcct := mkTokAcct abiVaultKey abiVaultKey 1_000_000
abbrev openDestAcct : ChainAcct := mkTokAcct abiWDestKey abiWOwnerKey 0
abbrev openUserTokAcct : ChainAcct := mkTokAcct abiWDestKey abiWOwnerKey 200_000

abbrev flatWithdrawAccts : List ChainAcct :=
  [openDexAcct, mkFlatPflAcct 300_000 0 0, openVaultAcct, openDestAcct, abiMintAcct]

abbrev openWithdrawAccts : List ChainAcct :=
  [openDexAcct, openPflAcct, openVaultAcct, openDestAcct, abiMintAcct, mkOpenMktAcct]

abbrev depColAccts : List ChainAcct :=
  [openDexAcct, mkFlatPflAcct 300_000 0 0,
   openVaultAcct, openUserTokAcct, abiMintAcct]

abbrev depInsAccts : List ChainAcct :=
  [openDexAcct, mkDexMktAcct 0 0,
   openVaultAcct, openUserTokAcct, abiMintAcct]

end Percolator.Core.Abi
