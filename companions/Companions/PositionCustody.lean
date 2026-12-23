/-
  Companions.PositionCustody
  Position NFTs over unmodified Toly Core (`percolator-lean` d8dee78). Open creates a Core portfolio whose Core owner is a
  PDA of this program and mints one NFT; the custody ops on the portfolio check the NFT holder (theorems below).

  Single source: each claim, limit and disclosed residual for this program is stated once, in `docs/nft-custody-spec.md`
  (sections Claims and Disclosed residuals). The comments in this file describe code and name rows or theorems; where they
  would restate a claim they point to the spec section by name. The theorems are stated at their declarations (the kernel checks them).

  Core facts this design uses (d8dee78, code read):
  - `PortfolioHeader.owner` is written by Op 5 `InitPortfolio` (`Core/SimpleOps.lean:260-269`, `PortfolioHeader.copy_owner`
    at :269), the one writer in Core's handlers (spec: Purpose).
  - The owner-gated Core ops compare the signer key with `portfolio.owner`: Op 7 `VaultOps.lean:71`, Op 11
    `TradeAndLiqOps.lean:145-146`, Op 19 `SimpleOps.lean:327`, Op 22 `SimpleOps.lean:358`, Op 23 `TradeAndLiqOps.lean:687`.
    Custody signs for the PDA with `invoke_signed`.
  - Deposit (Op 6), refresh (Op 10), liquidation (Op 12/13) and resolved-claim (Op 17) take no portfolio-owner signature in Core
    (`Core/VaultOps.lean:36-57`, `TypedAccounts.lean:70-82`, `:120-127`, `:143-164`, `:178-185`), and custody does not proxy them (spec: Outside calls).

  Instructions (1-byte opcode). Theorems for the holder check on ops 1-5 and 7 (PositionCustodyVerify):
  `withdraw_requires_holder : N1 handleWithdraw`, `trade_requires_holder : N1 handleTrade`,
  `twm_requires_holder : N1 handleTradeWithMatcher`, `matcher_requires_holder : N1 handleSetMatcher`,
  `close_requires_holder : N1 handleClose`, `transfer_requires_holder : N1 handleTransfer` (`N1` is defined there).
  0 Open       `[crec(W,S), opener(S), percProg, custPda, dex(W), portfolio(W), nftMint(W), openerTok(W), tokProg, cfg]`, data `[0, bump]`
               percProg/dex are compared with the pinned `cfg` (spec: Open checks); Core Op 5 (PDA-signed) + SPL MintTo 1 +
               FreezeAccount(openerTok) + SetAuthority(MintTokens -> None).
  Ops 1-5 and 7 share the prefix `[crec, holder(S), holderTok, percProg, custPda]`, then:
  1 Withdraw   `dex, pfl, destTok, mint, vaultPda, tokProg, +markets`   data `[1, amount:u64]`        -> Core Op 7
  2 Trade      `dex, mkt, custPfl, otherPfl, otherOwner(S), +markets`   data `[2, side, <Op 11 data>]` -> Core Op 11
  3 TradeWithMatcher `dex, custPfl, lpPfl, matcherProg, matcherCtx, +mkts/extra` data `[3, <Op 23 data>]` -> Core Op 23
  4 SetMatcher `pfl [, matcherCtx]`   data `[4]`                                                       -> Core Op 22
  5 Close      `pfl, nftMint, tokProg` (rent of pfl + crec + holderTok to the holder), data `[5]`:
               Core Op 19 + SPL Thaw + Burn + CloseAccount(holderTok) + close crec.
  6 InitConfig `[cfg(W), authority(S,W), selfProg, programData, percProg, dex, sysProg]`, data `[6, bump]`: creates
               `cfg = PDA["pccf", bump]`, which pins Core + Dex (spec: Accounts).
  7 Transfer   `pfl(W), nftMint, destTok(W), tokProg, destOwner(S), ixSysvar, +legMarkets`,
               data `[7, snapshot:32, deadlineSlot:u64, maxValueDrop:u64, maxMarkMove:u64, n x (kSide:u64, status:u8, markPrice:u64)]`.
               The custody op that moves the NFT (plain SPL moves of the frozen account: spec: Frozen NFT). Steps: clear the
               Core matcher binding (Op 22), thaw holderTok, move the NFT to destTok, freeze destTok (theorem
               `transfer_clears_binding`, statement in Verify).

  CLAIMS (v7.6, lane lean-custody-fix12, council lean-custody-r12). None are stated in this file. The claims are in
  `docs/nft-custody-spec.md`, section Claims, one bullet each (the bold names there are the section names used in the
  pointers). Theorem statements: at the declarations below and in PositionCustodyVerify.
  The disclosed residuals are in the spec section Disclosed residuals. `ci/check-custody-claims.sh` is an advisory lint of the
  surface text and `ci/check-custody-single-source.sh` greps for restated claims; neither judges meaning.
-/
import LeanSVM
import Percolator.Layout

namespace Companions.PositionCustody

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_CREC : UInt32 := 0x53554350 -- "PCUS"
def TAG_CUST   : UInt32 := 0x73756370 -- "pcus"
def EVT_OPEN     : UInt64 := 131
def EVT_WITHDRAW : UInt64 := 132
def EVT_TRADE    : UInt64 := 133
def EVT_TWM      : UInt64 := 134
def EVT_SETMATCH : UInt64 := 135
def EVT_CLOSE    : UInt64 := 136
def EVT_TRANSFER : UInt64 := 137
def EVT_CONFIG   : UInt64 := 138
def MAGIC_CCFG : UInt32 := 0x46434350 -- "PCCF"
def TAG_CCFG   : UInt32 := 0x66636370 -- "pccf"
/-- Rent-exempt minimum for the 80 B cfg: (128 + 80) * 3480 * 2 (same constant style as IM `INS_POOL_MIN_RENT_LAMPORTS`). -/
def CFG_RENT : UInt64 := 1447680
/-- SPL token-account `state` byte (offset 108): 1 Initialized, 2 Frozen. -/
def TOK_INITIALIZED : UInt8 := 1
def TOK_FROZEN      : UInt8 := 2
/-- `BPFLoaderUpgradeab1e11111111111111111111111` as 4 LE `UInt64` words. -/
def LOADER_UP_W0 : UInt64 := 0xb0a1884e91f6a802
def LOADER_UP_W1 : UInt64 := 0x2bae63f73e1510e2
def LOADER_UP_W2 : UInt64 := 0xd224c1163db9c200
def LOADER_UP_W3 : UInt64 := 0x00008004107a53c0
/-- `Sysvar1nstructions1111111111111111111111111` as 4 LE `UInt64` words (v4). -/
def IXS_W0 : UInt64 := 0x66d17b1817d5a706
def IXS_W1 : UInt64 := 0xc0c2fd5504d4da35
def IXS_W2 : UInt64 := 0xa57556218fc624c1
def IXS_W3 : UInt64 := 0x000000085fcbbadb
/-- Op 7 data (v6): `[7, snapshot:[u8;32], deadlineSlot:u64, maxValueDrop:u64, maxMarkMove:u64]` (57 B) then one 17 B leg
    commitment `(kSide:u64, status:u8, markPrice:u64)` per active portfolio leg, in leg-slot order (0..8 of them). -/
def XFER_BASE_LEN : UInt64 := 57
def XFER_LEG_LEN  : UInt64 := 17
def XFER_MAX_LEGS : UInt64 := 8
/-- Is `len` a valid v6 Op 7 data length (`57 + 17 n`, `n <= 8`)? -/
def xferLenOk (len : UInt64) : Bool :=
  len >= XFER_BASE_LEN && (len - XFER_BASE_LEN) % XFER_LEG_LEN == 0 && (len - XFER_BASE_LEN) / XFER_LEG_LEN <= XFER_MAX_LEGS

-- Error band 980-999 (specs/README.md).
namespace CErr
  def progMismatch  : UInt64 := 980 -- percProg != crec.percProg (or this program itself)
  def dexMismatch   : UInt64 := 981
  def notHolder     : UInt64 := 982 -- N1: holderTok is not (mint, owner == signer, amount 1, frozen)
  def badMint       : UInt64 := 983 -- NFT mint is not (SPL, decimals 0, supply 0, authority = custPda, freeze authority = custPda)
  def badPda        : UInt64 := 984 -- custPda is not PDA["pcus", crec, bump] (or signs at top level)
  def pflMismatch   : UInt64 := 985 -- portfolio != crec.portfolio
  def badTokenAcct  : UInt64 := 986 -- opener token account is not a fresh account of the NFT mint
  def badParams     : UInt64 := 987
  def badSide       : UInt64 := 988
  def birthMismatch : UInt64 := 989 -- read-back after a CPI disagrees with what was requested
  def mintMismatch  : UInt64 := 990 -- nftMint != crec.nftMint
  def badCfg        : UInt64 := 991 -- cfg is not the initialised custody config (v2)
  def notUpgradeAuth : UInt64 := 992 -- InitConfig signer is not this program's upgrade authority (v2)
  def snapshotMismatch : UInt64 := 993 -- Op 7: sha256(pfl key ‖ the 976 portfolio bytes) != the buyer's committed snapshot (v4)
  def saleExpired   : UInt64 := 994 -- Op 7: Clock.slot > the committed deadline slot (v4)
  def notLastIx     : UInt64 := 995 -- Op 7: not the last top-level instruction of its transaction / not the Instructions sysvar (v4) /
                                    --       (v5) not invoked directly at the top level (a wrapper program CPIs it)
  def legMarketMismatch : UInt64 := 996 -- Op 7 (v5): a leg-market account is not the leg's Core market (key, owner, size, magic)
  def valueDrift    : UInt64 := 997 -- Op 7 (v5): a leg market's status changed, or the summed K-drop cost since the commitment is
                                    --       above the committed `maxValueDrop` (v7: a cost past u64 saturates);
                                    --       (v6) a leg's mark differs from the committed one by over `maxMarkMove`
end CErr

/-! ### `CustodyCfg` (80 B, v2): the singleton pin of Core and the Dex. -/
namespace CfgOff
  def size        : UInt64 := 80
  def magic       : UInt64 := 0   -- u32 "PCCF"
  def bump        : UInt64 := 4   -- u8
  def percProg    : UInt64 := 8   -- Pubkey (Toly's certified Core program id on this cluster)
  def dex         : UInt64 := 40  -- Pubkey (our canonical Dex)
  def createdSlot : UInt64 := 72  -- u64
end CfgOff

theorem custody_cfg_layout_sizes_valid :
    CfgOff.createdSlot + 8 = CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    CfgOff.percProg + 32 = CfgOff.dex ∧ CfgOff.dex + 32 = CfgOff.createdSlot := by
  decide

/-! ### Exact byte offsets: `CustodyRec` (144 B). Fields are 8-aligned. -/

namespace RecOff
  def size        : UInt64 := 144
  def magic       : UInt64 := 0   -- u32 "PCUS" (0x44454144 "DEAD" once closed)
  def bump        : UInt64 := 4   -- u8, bump of custPda = PDA["pcus", crec.key, bump]
  def percProg    : UInt64 := 8   -- Pubkey (the Core program this position lives in)
  def dex         : UInt64 := 40  -- Pubkey
  def portfolio   : UInt64 := 72  -- Pubkey (the Core portfolio owned by custPda)
  def nftMint     : UInt64 := 104 -- Pubkey (SPL mint, decimals 0, supply 1)
  def createdSlot : UInt64 := 136 -- u64
end RecOff

theorem custody_layout_sizes_valid :
    RecOff.createdSlot + 8 = RecOff.size ∧ RecOff.size % 8 == 0 ∧
    RecOff.percProg + 32 = RecOff.dex ∧ RecOff.dex + 32 = RecOff.portfolio ∧
    RecOff.portfolio + 32 = RecOff.nftMint ∧ RecOff.nftMint + 32 = RecOff.createdSlot := by
  decide

/-! ### Pure holder-gate model and its proofs (0 `sorry`, standard axioms: `logs/axioms-custody-v7-fix9.log`)

  The runtime reads four facts from `holderTok` and the signer and requires `holderGate`: its mint equals `crec.nftMint`,
  its token-owner equals the signer key, amount == 1, state == Frozen. Custody freezes the NFT account at Open and after
  each Op 7 (spec: Frozen NFT). -/

-- repin: @[inline] so lean-svm's strict replay certifies the call site (an attribute change: body and proofs unchanged)
@[inline] def holderGate (mintEq ownerEq : Bool) (amount : UInt64) (state : UInt8) : Bool :=
  mintEq && ownerEq && amount == 1 && state == 2

/-- **THEOREM 1 (`holderGate_iff`)**: the gate holds iff the four conditions of N1 hold (statement below). -/
theorem holderGate_iff (m o : Bool) (a : UInt64) (s : UInt8) :
    holderGate m o a s = true ↔ (m = true ∧ o = true ∧ a = 1 ∧ s = 2) := by
  unfold holderGate
  simp [Bool.and_eq_true, and_assoc]

structure TokView where
  mintEq  : Bool
  ownerEq : Bool
  amount  : UInt64
  state   : UInt8

def TokView.passes (t : TokView) : Bool := holderGate t.mintEq t.ownerEq t.amount t.state

private theorem passes_le_sum (xs : List TokView) :
    (xs.filter TokView.passes).length ≤ (xs.map (fun t => t.amount.toNat)).sum := by
  induction xs with
  | nil => simp
  | cons t tl ih =>
    by_cases h : t.passes = true
    · have h1 : t.amount = 1 := ((holderGate_iff _ _ _ _).mp h).2.2.1
      have h2 : t.amount.toNat = 1 := by rw [h1]; rfl
      simp [h, h2]
      omega
    · simp [h]
      omega

/-- **THEOREM 2 (`n1_single_holder`)**: statement below; `xs` are the token accounts of the NFT mint, and the hypothesis is
    that their amounts sum to 1 or less (spec: N2). -/
theorem n1_single_holder (xs : List TokView)
    (hsupply : (xs.map (fun t => t.amount.toNat)).sum ≤ 1) :
    (xs.filter TokView.passes).length ≤ 1 :=
  Nat.le_trans (passes_le_sum xs) hsupply

/-- **THEOREM 3 (`n1_gate_blocks`)**: for an amount `a ≠ 1`, `holderGate m o a s = false` (statement below). -/
theorem n1_gate_blocks (m o : Bool) (a : UInt64) (s : UInt8) (h : a ≠ 1) :
    holderGate m o a s = false := by
  cases hg : holderGate m o a s with
  | false => rfl
  | true => exact absurd ((holderGate_iff m o a s).mp hg).2.2.1 h

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

/-- #392 (a record written or bound from an account with 0 lamports is deleted by the runtime at the end of the
    transaction, while its effect stays): a caller-supplied record must hold lamports before any store or bind.
    `lamports > 0` is enough, the runtime refuses a data account below the rent-exempt minimum. -/
def requireFunded (a : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports a) != 0) Err.accountNotRentExempt

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Seeds `["pcus", recKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array
    (same shape as `Launcher.writeSplitSeeds`, `PercolatorVault.writePvPdaSeeds` PV:595-605). -/
def writeCustSeeds (sbuf : Ptr) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_CUST
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 recKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr`
    (`RewardModule.verifyRewAuthPda` RM:524-544; copy of `Launcher.verifyPda3`). -/
@[noinline] def verifyPda3 (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr)
    (err : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) err

/-- The 32 bytes at `p` (4-aligned, e.g. SPL mint authority at +4) equal the key at `q` (8-aligned); 8 `u32` loads. -/
def key4Eq (p q : Ptr) : SolanaM Bool := do
  if (← loadU32 p 0)  != (← loadU32 q 0)  then return false
  if (← loadU32 p 4)  != (← loadU32 q 4)  then return false
  if (← loadU32 p 8)  != (← loadU32 q 8)  then return false
  if (← loadU32 p 12) != (← loadU32 q 12) then return false
  if (← loadU32 p 16) != (← loadU32 q 16) then return false
  if (← loadU32 p 20) != (← loadU32 q 20) then return false
  if (← loadU32 p 24) != (← loadU32 q 24) then return false
  return (← loadU32 p 28) == (← loadU32 q 28)

def checkRec (crec : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr crec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen crec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr crec) RecOff.magic) == MAGIC_CREC) PErr.invalidMagic

/-- A genuine Core `Dex` owned by `percProg`. -/
def checkCoreDex (dex percProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic

/-- N1 plus the bindings the proxied ops need. Accounts are the shared prefix
    `[crec, holder(S), holderTok, percProg, custPda]`.
    - holderTok: classic SPL Token account (165 B), mint == `crec.nftMint`, token owner == `holder`,
      amount == 1, state Frozen (`holderGate`; v2);
    - `percProg == crec.percProg`; `custPda == PDA["pcus", crec, crec.bump]` and it does not sign at top level. -/
def checkHolder (crec holder holderTok percProg custPda : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireNonDup crec; requireNonDup holder; requireNonDup holderTok; requireNonDup percProg
  requireNonDup custPda
  checkRec crec progId
  let rData := AccountView.dataPtr crec
  SolanaM.require (← AccountView.isSigner holder) Err.missingRequiredSignature
  -- N1: the holder gate
  SolanaM.require (← LeanSVM.Token2022.keyIsSplToken (AccountView.ownerPtr holderTok)) CErr.notHolder
  SolanaM.require ((← AccountView.dataLen holderTok) == 165) CErr.notHolder
  let tData := AccountView.dataPtr holderTok
  let mintEq  ← pubkeyEq tData (rData + RecOff.nftMint)
  let ownerEq ← pubkeyEq (tData + 32) (AccountView.keyPtr holder)
  SolanaM.require (holderGate mintEq ownerEq (← loadU64 tData 64) (← loadU8 tData 108)) CErr.notHolder
  -- bindings
  requireKeyEq (AccountView.keyPtr percProg) (rData + RecOff.percProg) CErr.progMismatch
  SolanaM.require (!(← AccountView.isSigner custPda)) CErr.badPda
  verifyPda3 TAG_CUST (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump) progId
    (AccountView.keyPtr custPda) CErr.badPda

/-! ### CPIs (one `@[noinline]` function per call, as in `Launcher.lean` / `PercolatorVault.lean`) -/

/-- Append `nTrail` trailing accounts (non-dup, signer flag 0, writable flag copied from the caller's) to CPI
    `metas`/`infos`. The loop has 8 iterations (lean-svm TraceSpillSafe); the callers refuse `nTrail > 8` with badParams
    (spec: Trailing accounts). Pattern: `PercolatorVault.appendTrailReadonlyLoop` PV:1000-1013. -/
def appendTrailLoop (cur : AccountView) (metas infos : Ptr) (i nTrail : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < nTrail then
      requireNonDup cur
      let wr ← AccountView.isWritable cur
      writeMeta (metas + i * 16) cur (if wr then 1 else 0) 0
      writeAccountInfo (infos + i * 56) cur
      if i + 1 < nTrail then
        let next ← AccountView.nextCursor cur
        appendTrailLoop next metas infos (i + 1) nTrail
termination_by (16 - i.toNat)
decreasing_by
  have hlt : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Core Op 5 `InitPortfolio` `[dex(W), pfl(W), owner = custPda (S)]`, signed by `["pcus", crec, bump]`
    (`PercolatorVault.cpiInitPvPortfolio` PV:960-977). The runtime derives the PDA from the seeds. -/
@[noinline] def cpiInitPortfolio (percProg dex pfl custPda : AccountView)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.initPortfolio
  writeMeta metas        dex     1 0
  writeMeta (metas + 16) pfl     1 0
  writeMeta (metas + 32) custPda 0 1
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) custPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writeCustSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-- SPL Token `SetAuthority` (opcode 6): authority type `MintTokens` (0) -> `None`, signed by custPda.
    Accounts `[mint(W), currentAuthority(S)]`, data `[6, 0, 0]` (spec: N3). -/
@[noinline] def cpiRevokeMintAuth (tokProg nftMint custPda : AccountView)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 192
  storeU8 data 0 6
  storeU8 data 1 0
  storeU8 data 2 0
  writeMeta metas        nftMint 1 0
  writeMeta (metas + 16) custPda 0 1
  writeAccountInfo infos        nftMint
  writeAccountInfo (infos + 56) custPda
  writeInstruction buf (AccountView.keyPtr tokProg) metas 2 data 3
  let signersArr ← writeCustSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 2 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Core Op 7 `WithdrawCollateral` `[dex(W), pfl(W), owner = custPda (S), destTok(W), mint, vaultPda(W), tokProg, +markets]`
    (shape of `PercolatorVault.cpiVaultTransfer7` PV:1000-1040). `destTok` is chosen by the holder. -/
@[noinline] def cpiWithdraw (percProg dex pfl custPda destTok mint vaultPda tokProg : AccountView)
    (trailStart : AccountView) (nTrail amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (nTrail <= 8) CErr.badParams
  let buf ← stackAlloc 1792
  let metas := buf + 40
  let infos := buf + 408
  let data  := buf + 1696
  let sbuf  := buf + 1712
  storeU8  data 0 IxOp.withdrawCollateral
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) pfl      1 0
  writeMeta (metas + 32) custPda  0 1
  writeMeta (metas + 48) destTok  1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) vaultPda 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) custPda
  writeAccountInfo (infos + 168) destTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  if nTrail > 0 then
    appendTrailLoop trailStart (metas + 112) (infos + 392) 0 nTrail
  let nAccs := 7 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data 9
  let signersArr ← writeCustSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos nAccs signersArr 1
  SolanaM.require (rc == 0) rc

-- repin: lean-svm's strict replay (cursor-scratch policy) rejects `sol_memcpy_` nodes, so the variable-length copy of the
-- caller's instruction data into the CPI data buffer is written as guarded byte copies at constant offsets: byte q of the
-- source is copied iff `len > q`, so bytes [0, len) are copied (what `memcpy dst src len` did), and the bytes past `len`
-- are neither read nor written. cpiTrade passes len = ixLen - 2 (its entry check caps ixLen at 25, so len 23 is the top value); cpiTwm passes
-- len = ixLen - 1 (capped at 152, top value 151).
def copyIxData23 (dst src : Ptr) (len : UInt64) : SolanaM Unit := do
  if len > 0 then storeU8 dst 0 (← loadU8 src 0)
  if len > 1 then storeU8 dst 1 (← loadU8 src 1)
  if len > 2 then storeU8 dst 2 (← loadU8 src 2)
  if len > 3 then storeU8 dst 3 (← loadU8 src 3)
  if len > 4 then storeU8 dst 4 (← loadU8 src 4)
  if len > 5 then storeU8 dst 5 (← loadU8 src 5)
  if len > 6 then storeU8 dst 6 (← loadU8 src 6)
  if len > 7 then storeU8 dst 7 (← loadU8 src 7)
  if len > 8 then storeU8 dst 8 (← loadU8 src 8)
  if len > 9 then storeU8 dst 9 (← loadU8 src 9)
  if len > 10 then storeU8 dst 10 (← loadU8 src 10)
  if len > 11 then storeU8 dst 11 (← loadU8 src 11)
  if len > 12 then storeU8 dst 12 (← loadU8 src 12)
  if len > 13 then storeU8 dst 13 (← loadU8 src 13)
  if len > 14 then storeU8 dst 14 (← loadU8 src 14)
  if len > 15 then storeU8 dst 15 (← loadU8 src 15)
  if len > 16 then storeU8 dst 16 (← loadU8 src 16)
  if len > 17 then storeU8 dst 17 (← loadU8 src 17)
  if len > 18 then storeU8 dst 18 (← loadU8 src 18)
  if len > 19 then storeU8 dst 19 (← loadU8 src 19)
  if len > 20 then storeU8 dst 20 (← loadU8 src 20)
  if len > 21 then storeU8 dst 21 (← loadU8 src 21)
  if len > 22 then storeU8 dst 22 (← loadU8 src 22)

def copyIxData151 (dst src : Ptr) (len : UInt64) : SolanaM Unit := do
  if len > 0 then storeU8 dst 0 (← loadU8 src 0)
  if len > 1 then storeU8 dst 1 (← loadU8 src 1)
  if len > 2 then storeU8 dst 2 (← loadU8 src 2)
  if len > 3 then storeU8 dst 3 (← loadU8 src 3)
  if len > 4 then storeU8 dst 4 (← loadU8 src 4)
  if len > 5 then storeU8 dst 5 (← loadU8 src 5)
  if len > 6 then storeU8 dst 6 (← loadU8 src 6)
  if len > 7 then storeU8 dst 7 (← loadU8 src 7)
  if len > 8 then storeU8 dst 8 (← loadU8 src 8)
  if len > 9 then storeU8 dst 9 (← loadU8 src 9)
  if len > 10 then storeU8 dst 10 (← loadU8 src 10)
  if len > 11 then storeU8 dst 11 (← loadU8 src 11)
  if len > 12 then storeU8 dst 12 (← loadU8 src 12)
  if len > 13 then storeU8 dst 13 (← loadU8 src 13)
  if len > 14 then storeU8 dst 14 (← loadU8 src 14)
  if len > 15 then storeU8 dst 15 (← loadU8 src 15)
  if len > 16 then storeU8 dst 16 (← loadU8 src 16)
  if len > 17 then storeU8 dst 17 (← loadU8 src 17)
  if len > 18 then storeU8 dst 18 (← loadU8 src 18)
  if len > 19 then storeU8 dst 19 (← loadU8 src 19)
  if len > 20 then storeU8 dst 20 (← loadU8 src 20)
  if len > 21 then storeU8 dst 21 (← loadU8 src 21)
  if len > 22 then storeU8 dst 22 (← loadU8 src 22)
  if len > 23 then storeU8 dst 23 (← loadU8 src 23)
  if len > 24 then storeU8 dst 24 (← loadU8 src 24)
  if len > 25 then storeU8 dst 25 (← loadU8 src 25)
  if len > 26 then storeU8 dst 26 (← loadU8 src 26)
  if len > 27 then storeU8 dst 27 (← loadU8 src 27)
  if len > 28 then storeU8 dst 28 (← loadU8 src 28)
  if len > 29 then storeU8 dst 29 (← loadU8 src 29)
  if len > 30 then storeU8 dst 30 (← loadU8 src 30)
  if len > 31 then storeU8 dst 31 (← loadU8 src 31)
  if len > 32 then storeU8 dst 32 (← loadU8 src 32)
  if len > 33 then storeU8 dst 33 (← loadU8 src 33)
  if len > 34 then storeU8 dst 34 (← loadU8 src 34)
  if len > 35 then storeU8 dst 35 (← loadU8 src 35)
  if len > 36 then storeU8 dst 36 (← loadU8 src 36)
  if len > 37 then storeU8 dst 37 (← loadU8 src 37)
  if len > 38 then storeU8 dst 38 (← loadU8 src 38)
  if len > 39 then storeU8 dst 39 (← loadU8 src 39)
  if len > 40 then storeU8 dst 40 (← loadU8 src 40)
  if len > 41 then storeU8 dst 41 (← loadU8 src 41)
  if len > 42 then storeU8 dst 42 (← loadU8 src 42)
  if len > 43 then storeU8 dst 43 (← loadU8 src 43)
  if len > 44 then storeU8 dst 44 (← loadU8 src 44)
  if len > 45 then storeU8 dst 45 (← loadU8 src 45)
  if len > 46 then storeU8 dst 46 (← loadU8 src 46)
  if len > 47 then storeU8 dst 47 (← loadU8 src 47)
  if len > 48 then storeU8 dst 48 (← loadU8 src 48)
  if len > 49 then storeU8 dst 49 (← loadU8 src 49)
  if len > 50 then storeU8 dst 50 (← loadU8 src 50)
  if len > 51 then storeU8 dst 51 (← loadU8 src 51)
  if len > 52 then storeU8 dst 52 (← loadU8 src 52)
  if len > 53 then storeU8 dst 53 (← loadU8 src 53)
  if len > 54 then storeU8 dst 54 (← loadU8 src 54)
  if len > 55 then storeU8 dst 55 (← loadU8 src 55)
  if len > 56 then storeU8 dst 56 (← loadU8 src 56)
  if len > 57 then storeU8 dst 57 (← loadU8 src 57)
  if len > 58 then storeU8 dst 58 (← loadU8 src 58)
  if len > 59 then storeU8 dst 59 (← loadU8 src 59)
  if len > 60 then storeU8 dst 60 (← loadU8 src 60)
  if len > 61 then storeU8 dst 61 (← loadU8 src 61)
  if len > 62 then storeU8 dst 62 (← loadU8 src 62)
  if len > 63 then storeU8 dst 63 (← loadU8 src 63)
  if len > 64 then storeU8 dst 64 (← loadU8 src 64)
  if len > 65 then storeU8 dst 65 (← loadU8 src 65)
  if len > 66 then storeU8 dst 66 (← loadU8 src 66)
  if len > 67 then storeU8 dst 67 (← loadU8 src 67)
  if len > 68 then storeU8 dst 68 (← loadU8 src 68)
  if len > 69 then storeU8 dst 69 (← loadU8 src 69)
  if len > 70 then storeU8 dst 70 (← loadU8 src 70)
  if len > 71 then storeU8 dst 71 (← loadU8 src 71)
  if len > 72 then storeU8 dst 72 (← loadU8 src 72)
  if len > 73 then storeU8 dst 73 (← loadU8 src 73)
  if len > 74 then storeU8 dst 74 (← loadU8 src 74)
  if len > 75 then storeU8 dst 75 (← loadU8 src 75)
  if len > 76 then storeU8 dst 76 (← loadU8 src 76)
  if len > 77 then storeU8 dst 77 (← loadU8 src 77)
  if len > 78 then storeU8 dst 78 (← loadU8 src 78)
  if len > 79 then storeU8 dst 79 (← loadU8 src 79)
  if len > 80 then storeU8 dst 80 (← loadU8 src 80)
  if len > 81 then storeU8 dst 81 (← loadU8 src 81)
  if len > 82 then storeU8 dst 82 (← loadU8 src 82)
  if len > 83 then storeU8 dst 83 (← loadU8 src 83)
  if len > 84 then storeU8 dst 84 (← loadU8 src 84)
  if len > 85 then storeU8 dst 85 (← loadU8 src 85)
  if len > 86 then storeU8 dst 86 (← loadU8 src 86)
  if len > 87 then storeU8 dst 87 (← loadU8 src 87)
  if len > 88 then storeU8 dst 88 (← loadU8 src 88)
  if len > 89 then storeU8 dst 89 (← loadU8 src 89)
  if len > 90 then storeU8 dst 90 (← loadU8 src 90)
  if len > 91 then storeU8 dst 91 (← loadU8 src 91)
  if len > 92 then storeU8 dst 92 (← loadU8 src 92)
  if len > 93 then storeU8 dst 93 (← loadU8 src 93)
  if len > 94 then storeU8 dst 94 (← loadU8 src 94)
  if len > 95 then storeU8 dst 95 (← loadU8 src 95)
  if len > 96 then storeU8 dst 96 (← loadU8 src 96)
  if len > 97 then storeU8 dst 97 (← loadU8 src 97)
  if len > 98 then storeU8 dst 98 (← loadU8 src 98)
  if len > 99 then storeU8 dst 99 (← loadU8 src 99)
  if len > 100 then storeU8 dst 100 (← loadU8 src 100)
  if len > 101 then storeU8 dst 101 (← loadU8 src 101)
  if len > 102 then storeU8 dst 102 (← loadU8 src 102)
  if len > 103 then storeU8 dst 103 (← loadU8 src 103)
  if len > 104 then storeU8 dst 104 (← loadU8 src 104)
  if len > 105 then storeU8 dst 105 (← loadU8 src 105)
  if len > 106 then storeU8 dst 106 (← loadU8 src 106)
  if len > 107 then storeU8 dst 107 (← loadU8 src 107)
  if len > 108 then storeU8 dst 108 (← loadU8 src 108)
  if len > 109 then storeU8 dst 109 (← loadU8 src 109)
  if len > 110 then storeU8 dst 110 (← loadU8 src 110)
  if len > 111 then storeU8 dst 111 (← loadU8 src 111)
  if len > 112 then storeU8 dst 112 (← loadU8 src 112)
  if len > 113 then storeU8 dst 113 (← loadU8 src 113)
  if len > 114 then storeU8 dst 114 (← loadU8 src 114)
  if len > 115 then storeU8 dst 115 (← loadU8 src 115)
  if len > 116 then storeU8 dst 116 (← loadU8 src 116)
  if len > 117 then storeU8 dst 117 (← loadU8 src 117)
  if len > 118 then storeU8 dst 118 (← loadU8 src 118)
  if len > 119 then storeU8 dst 119 (← loadU8 src 119)
  if len > 120 then storeU8 dst 120 (← loadU8 src 120)
  if len > 121 then storeU8 dst 121 (← loadU8 src 121)
  if len > 122 then storeU8 dst 122 (← loadU8 src 122)
  if len > 123 then storeU8 dst 123 (← loadU8 src 123)
  if len > 124 then storeU8 dst 124 (← loadU8 src 124)
  if len > 125 then storeU8 dst 125 (← loadU8 src 125)
  if len > 126 then storeU8 dst 126 (← loadU8 src 126)
  if len > 127 then storeU8 dst 127 (← loadU8 src 127)
  if len > 128 then storeU8 dst 128 (← loadU8 src 128)
  if len > 129 then storeU8 dst 129 (← loadU8 src 129)
  if len > 130 then storeU8 dst 130 (← loadU8 src 130)
  if len > 131 then storeU8 dst 131 (← loadU8 src 131)
  if len > 132 then storeU8 dst 132 (← loadU8 src 132)
  if len > 133 then storeU8 dst 133 (← loadU8 src 133)
  if len > 134 then storeU8 dst 134 (← loadU8 src 134)
  if len > 135 then storeU8 dst 135 (← loadU8 src 135)
  if len > 136 then storeU8 dst 136 (← loadU8 src 136)
  if len > 137 then storeU8 dst 137 (← loadU8 src 137)
  if len > 138 then storeU8 dst 138 (← loadU8 src 138)
  if len > 139 then storeU8 dst 139 (← loadU8 src 139)
  if len > 140 then storeU8 dst 140 (← loadU8 src 140)
  if len > 141 then storeU8 dst 141 (← loadU8 src 141)
  if len > 142 then storeU8 dst 142 (← loadU8 src 142)
  if len > 143 then storeU8 dst 143 (← loadU8 src 143)
  if len > 144 then storeU8 dst 144 (← loadU8 src 144)
  if len > 145 then storeU8 dst 145 (← loadU8 src 145)
  if len > 146 then storeU8 dst 146 (← loadU8 src 146)
  if len > 147 then storeU8 dst 147 (← loadU8 src 147)
  if len > 148 then storeU8 dst 148 (← loadU8 src 148)
  if len > 149 then storeU8 dst 149 (← loadU8 src 149)
  if len > 150 then storeU8 dst 150 (← loadU8 src 150)

/-- Core Op 11 `Trade` `[dex(W), mkt(W), pflL(W), ownerL(S), pflS(W), ownerS(S), +markets]` with the custody portfolio
    on the LONG side (`custLong`) or the SHORT side; `pflA/ownA` fill Core's L slots and `pflB/ownB` its S slots, so the
    caller passes `(custPfl, custPda, otherPfl, otherOwner)` for long and `(otherPfl, otherOwner, custPfl, custPda)`
    for short. Core data = `[11] ++ ix[2..]`. -/
@[noinline] def cpiTrade (percProg dex mkt pflA ownA pflB ownB : AccountView)
    (ixPtr : Ptr) (ixLen : UInt64) (trailStart : AccountView) (nTrail : UInt64)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (nTrail <= 8 && ixLen >= 3 && ixLen <= 25) CErr.badParams
  let buf ← stackAlloc 1728
  let metas := buf + 40
  let infos := buf + 392
  let data  := buf + 1624
  let sbuf  := buf + 1648
  storeU8 data 0 IxOp.trade
  copyIxData23 (data + 1) (ixPtr + 2) (ixLen - 2) -- repin: was memcpy (data + 1) (ixPtr + 2) (ixLen - 2)
  writeMeta metas        dex  1 0
  writeMeta (metas + 16) mkt  1 0
  writeMeta (metas + 32) pflA 1 0
  writeMeta (metas + 48) ownA 0 1
  writeMeta (metas + 64) pflB 1 0
  writeMeta (metas + 80) ownB 0 1
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) pflA
  writeAccountInfo (infos + 168) ownA
  writeAccountInfo (infos + 224) pflB
  writeAccountInfo (infos + 280) ownB
  if nTrail > 0 then
    appendTrailLoop trailStart (metas + 96) (infos + 336) 0 nTrail
  let nAccs := 6 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data (ixLen - 1)
  let signersArr ← writeCustSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos nAccs signersArr 1
  SolanaM.require (rc == 0) rc

/-- Core Op 23 `TradeWithMatcher` `[dex(W), takerPfl = custPfl (W), takerOwner = custPda (S), lpPfl(W), matcherProg,
    matcherCtx(W), +markets (W) / extra]`. Core data = `[23] ++ ix[1..]` (`2 + 18k` B). -/
@[noinline] def cpiTwm (percProg dex custPfl custPda lpPfl matcherProg matcherCtx : AccountView)
    (ixPtr : Ptr) (ixLen : UInt64) (trailStart : AccountView) (nTrail : UInt64)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (nTrail <= 8 && ixLen >= 2 && ixLen <= 152) CErr.badParams
  let buf ← stackAlloc 1856
  let metas := buf + 40
  let infos := buf + 392
  let data  := buf + 1624
  let sbuf  := buf + 1776
  storeU8 data 0 IxOp.tradeWithMatcher
  copyIxData151 (data + 1) (ixPtr + 1) (ixLen - 1) -- repin: was memcpy (data + 1) (ixPtr + 1) (ixLen - 1)
  writeMeta metas        dex         1 0
  writeMeta (metas + 16) custPfl     1 0
  writeMeta (metas + 32) custPda     0 1
  writeMeta (metas + 48) lpPfl       1 0
  writeMeta (metas + 64) matcherProg 0 0
  writeMeta (metas + 80) matcherCtx  1 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  custPfl
  writeAccountInfo (infos + 112) custPda
  writeAccountInfo (infos + 168) lpPfl
  writeAccountInfo (infos + 224) matcherProg
  writeAccountInfo (infos + 280) matcherCtx
  if nTrail > 0 then
    appendTrailLoop trailStart (metas + 96) (infos + 336) 0 nTrail
  let nAccs := 6 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data ixLen
  let signersArr ← writeCustSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos nAccs signersArr 1
  SolanaM.require (rc == 0) rc

/-- Core Op 22 `SetPortfolioMatcher` `[pfl(W), owner = custPda (S), matcherCtx]`: bind the LP matcher context. -/
@[noinline] def cpiBindMatcher (percProg pfl custPda matcherCtx : AccountView)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.setPortfolioMatcher
  writeMeta metas        pfl        1 0
  writeMeta (metas + 16) custPda    0 1
  writeMeta (metas + 32) matcherCtx 0 0
  writeAccountInfo infos         pfl
  writeAccountInfo (infos + 56)  custPda
  writeAccountInfo (infos + 112) matcherCtx
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writeCustSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Core Op 22 without a third account clears the binding: `[pfl(W), owner = custPda (S)]`. -/
@[noinline] def cpiClearMatcher (percProg pfl custPda : AccountView)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.setPortfolioMatcher
  writeMeta metas        pfl     1 0
  writeMeta (metas + 16) custPda 0 1
  writeAccountInfo infos        pfl
  writeAccountInfo (infos + 56) custPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 2 data 1
  let signersArr ← writeCustSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 2 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Core Op 19 `CloseAccount` `[acc = portfolio (W), authority = custPda (S), dest (W)]`. -/
@[noinline] def cpiClosePortfolio (percProg pfl custPda dest : AccountView)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.closeAccount
  writeMeta metas        pfl     1 0
  writeMeta (metas + 16) custPda 0 1
  writeMeta (metas + 32) dest    1 0
  writeAccountInfo infos         pfl
  writeAccountInfo (infos + 56)  custPda
  writeAccountInfo (infos + 112) dest
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writeCustSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-- SPL Token `FreezeAccount` (opcode 10) or `ThawAccount` (opcode 11) of an NFT token account, signed by custPda
    (the mint's freeze authority). Accounts `[account(W), mint, freezeAuthority = custPda (S)]`, data `[op]`. -/
@[noinline] def cpiFreezeThaw (tokProg account nftMint custPda : AccountView) (op : UInt8)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 op
  writeMeta metas        account 1 0
  writeMeta (metas + 16) nftMint 0 0
  writeMeta (metas + 32) custPda 0 1
  writeAccountInfo infos         account
  writeAccountInfo (infos + 56)  nftMint
  writeAccountInfo (infos + 112) custPda
  writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 1
  let signersArr ← writeCustSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-- SPL Token `CloseAccount` (opcode 9) of the (empty, thawed) holder token account, signed by the holder at top level.
    Accounts `[account(W), dest(W), owner(S)]`, data `[9]`. The token-account rent goes to the holder. -/
@[noinline] def cpiCloseTokAcct (tokProg account dest owner : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 264
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8 data 0 9
  writeMeta metas        account 1 0
  writeMeta (metas + 16) dest    1 0
  writeMeta (metas + 32) owner   0 1
  writeAccountInfo infos         account
  writeAccountInfo (infos + 56)  dest
  writeAccountInfo (infos + 112) owner
  writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 1
  let rc ← sysInvokeSignedC buf infos 3 0 0
  SolanaM.require (rc == 0) rc

/-- Seeds `["pccf", bump]` in `sbuf` (48 B): returns the 1-entry signer array. -/
def writeCfgSeeds (sbuf : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 40
  storeU32 sbuf 0 TAG_CCFG
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 (sbuf + 4); storeU64 seedsArr 24 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 2
  return signersArr

/-- System `Allocate` (opcode 8) of the cfg PDA, signed by `["pccf", bump]` (IM `systemAllocateInsPoolSigned` IM:287). -/
@[noinline] def cpiAllocCfg (sysProg cfg : AccountView) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 184
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  storeU32 data 0 8
  storeU64 data 4 CfgOff.size
  writeMeta metas cfg 1 1
  writeAccountInfo infos cfg
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let signersArr ← writeCfgSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- System `Assign` (opcode 1) of the cfg PDA to this program, signed by `["pccf", bump]` (IM:309). -/
@[noinline] def cpiAssignCfg (sysProg cfg : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 208
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  storeU32 data 0 1
  pubkeyCopy (data + 4) progId
  writeMeta metas cfg 1 1
  writeAccountInfo infos cfg
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let signersArr ← writeCfgSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- The 32 bytes at an UNALIGNED `p` equal the key at `q` (copied to an aligned stack slot first). -/
-- repin: lean-svm's strict replay rejects the memcpy-to-stack + pubkeyEq form; the same 32-byte comparison as byte loads
-- (no alignment needed, no memory written; early exit as `key4Eq`).
@[noinline] def keyAtEq (p q : Ptr) : SolanaM Bool := do
  if (← loadU8 p 0) != (← loadU8 q 0) then return false
  if (← loadU8 p 1) != (← loadU8 q 1) then return false
  if (← loadU8 p 2) != (← loadU8 q 2) then return false
  if (← loadU8 p 3) != (← loadU8 q 3) then return false
  if (← loadU8 p 4) != (← loadU8 q 4) then return false
  if (← loadU8 p 5) != (← loadU8 q 5) then return false
  if (← loadU8 p 6) != (← loadU8 q 6) then return false
  if (← loadU8 p 7) != (← loadU8 q 7) then return false
  if (← loadU8 p 8) != (← loadU8 q 8) then return false
  if (← loadU8 p 9) != (← loadU8 q 9) then return false
  if (← loadU8 p 10) != (← loadU8 q 10) then return false
  if (← loadU8 p 11) != (← loadU8 q 11) then return false
  if (← loadU8 p 12) != (← loadU8 q 12) then return false
  if (← loadU8 p 13) != (← loadU8 q 13) then return false
  if (← loadU8 p 14) != (← loadU8 q 14) then return false
  if (← loadU8 p 15) != (← loadU8 q 15) then return false
  if (← loadU8 p 16) != (← loadU8 q 16) then return false
  if (← loadU8 p 17) != (← loadU8 q 17) then return false
  if (← loadU8 p 18) != (← loadU8 q 18) then return false
  if (← loadU8 p 19) != (← loadU8 q 19) then return false
  if (← loadU8 p 20) != (← loadU8 q 20) then return false
  if (← loadU8 p 21) != (← loadU8 q 21) then return false
  if (← loadU8 p 22) != (← loadU8 q 22) then return false
  if (← loadU8 p 23) != (← loadU8 q 23) then return false
  if (← loadU8 p 24) != (← loadU8 q 24) then return false
  if (← loadU8 p 25) != (← loadU8 q 25) then return false
  if (← loadU8 p 26) != (← loadU8 q 26) then return false
  if (← loadU8 p 27) != (← loadU8 q 27) then return false
  if (← loadU8 p 28) != (← loadU8 q 28) then return false
  if (← loadU8 p 29) != (← loadU8 q 29) then return false
  if (← loadU8 p 30) != (← loadU8 q 30) then return false
  return (← loadU8 p 31) == (← loadU8 q 31)

/-- The four LE words at `k` are `BPFLoaderUpgradeab1e11111111111111111111111`. -/
def keyIsUpgradeableLoader (k : Ptr) : SolanaM Bool := do
  return (← loadU64 k 0) == LOADER_UP_W0 && (← loadU64 k 8) == LOADER_UP_W1 &&
         (← loadU64 k 16) == LOADER_UP_W2 && (← loadU64 k 24) == LOADER_UP_W3

/-- The canonical config address (v3, council lean-custody-r2 finding 3): the PDA of seeds `["pccf"]` with the canonical
    bump (the first valid bump from 255 down, as `sol_try_find_program_address` searches). Returns that bump (spec: Accounts). -/
@[noinline] def requireCanonicalCfg (cfg : AccountView) (progId : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 72
  let seedsArr := buf + 8
  let addrOut  := buf + 24
  let bumpOut  := buf + 56
  storeU32 buf 0 TAG_CCFG
  storeU64 seedsArr 0 buf
  storeU64 seedsArr 8 4
  let rc ← tryFindProgramAddress seedsArr 1 progId addrOut bumpOut
  SolanaM.require (rc == 0) CErr.badCfg
  SolanaM.require (← pubkeyEq addrOut (AccountView.keyPtr cfg)) CErr.badCfg
  loadU8 bumpOut 0

-- repin: lean-svm's strict replay rejects UInt8 operations (`==`, `.toNat`, xor, ...) on a UInt8 RETURNED by a noinline
-- function, so the InitConfig bump comparison moves into this variant of `requireCanonicalCfg` (same checks, same order,
-- same error code `CErr.badCfg`; the comparison `canonical bump == ix bump` runs right after the same two checks).
@[noinline] def requireCanonicalCfgBump (cfg : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 72
  let seedsArr := buf + 8
  let addrOut  := buf + 24
  let bumpOut  := buf + 56
  storeU32 buf 0 TAG_CCFG
  storeU64 seedsArr 0 buf
  storeU64 seedsArr 8 4
  let rc ← tryFindProgramAddress seedsArr 1 progId addrOut bumpOut
  SolanaM.require (rc == 0) CErr.badCfg
  SolanaM.require (← pubkeyEq addrOut (AccountView.keyPtr cfg)) CErr.badCfg
  SolanaM.require ((← loadU8 bumpOut 0) == bump) CErr.badCfg

/-- The initialised custody config (v2): owned by this program, 80 B, magic "PCCF", at the canonical PDA address. Lookalike
    configs: spec: Accounts. -/
def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) CErr.badCfg
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) CErr.badCfg
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_CCFG) CErr.badCfg
  let _ ← requireCanonicalCfg cfg progId

/-- A classic SPL token account of `nftMint` that may RECEIVE the NFT (Open's openerTok, Transfer's destTok):
    165 B, mint == nftMint, amount 0, state Initialized (not frozen), delegate None, close authority None (spec: Op 7 destination and data). The caller checks the token owner where it needs it. -/
def checkFreshNftTokAcct (tok nftMint tokProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tok) (AccountView.keyPtr tokProg)) CErr.badTokenAcct
  SolanaM.require ((← AccountView.dataLen tok) == 165) CErr.badTokenAcct
  let tData := AccountView.dataPtr tok
  requireKeyEq tData (AccountView.keyPtr nftMint) CErr.badTokenAcct
  SolanaM.require ((← loadU64 tData 64) == 0 && (← loadU8 tData 108) == TOK_INITIALIZED) CErr.badTokenAcct
  SolanaM.require ((← loadU32 tData 72) == 0 && (← loadU8 tData 129) == 0) CErr.badTokenAcct -- delegate / close auth None

/-! ### Instructions -/

/-- Mint-state check at Open: a fresh classic-SPL mint we can control then freeze at supply 1. -/
def checkFreshNftMint (mint tokProg custPda : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg)) CErr.badMint
  SolanaM.require ((← AccountView.dataLen mint) == 82) CErr.badMint
  let m := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 m 0) == 1) CErr.badMint                       -- mint authority is Some
  SolanaM.require (← key4Eq (m + 4) (AccountView.keyPtr custPda)) CErr.badMint -- ... and it is custPda
  SolanaM.require ((← loadU32 m 36) == 0 && (← loadU32 m 40) == 0) CErr.badMint -- supply 0
  SolanaM.require ((← loadU8 m 44) == 0) CErr.badMint                       -- decimals 0
  SolanaM.require ((← loadU8 m 45) == 1) CErr.badMint                       -- initialized
  -- v2: the freeze authority is Some(custPda), else 983
  SolanaM.require ((← loadU16 m 46) == 1 && (← loadU16 m 48) == 0) CErr.badMint
  SolanaM.require (← keyAtEq (m + 50) (AccountView.keyPtr custPda)) CErr.badMint

/-- Mint-state check after Open (N3): supply 1, mint authority None, freeze authority custPda, the opener's NFT account
    frozen; else 989. -/
def checkFinalNftMint (mint openerTok custPda : AccountView) : SolanaM Unit := do
  let m := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 m 0) == 0) CErr.birthMismatch                 -- mint authority None
  SolanaM.require ((← loadU32 m 36) == 1 && (← loadU32 m 40) == 0) CErr.birthMismatch -- supply 1
  SolanaM.require ((← loadU16 m 46) == 1 && (← loadU16 m 48) == 0) CErr.birthMismatch
  SolanaM.require (← keyAtEq (m + 50) (AccountView.keyPtr custPda)) CErr.birthMismatch
  let t := AccountView.dataPtr openerTok
  SolanaM.require ((← loadU64 t 64) == 1 && (← loadU8 t 108) == TOK_FROZEN) CErr.birthMismatch

/-- Op 0 (`Open`): bind a freshly created Core portfolio to a PDA owner, mint the position NFT to the opener and set the
    supply to 1. Accounts (10): `0. crec (W,S)` fresh 144 B owned by this program, `1. opener (S)`, `2. percProg`,
    `3. custPda`, `4. dex (W)`, `5. portfolio (W)` fresh Core-owned account, `6. nftMint (W)` classic SPL mint (decimals 0,
    supply 0, authority custPda, freeze authority custPda), `7. openerTok (W)` fresh token account of the mint owned by
    `opener`, `8. tokProg`, `9. cfg` (v2: the pinned Core program id and Dex). Ix data (2 B): `[0, bump]`. The fresh accounts
    may be created in an earlier transaction; Open checks that `crec` signs (code read). Open on a portfolio another key had
    initialised: spec: Open checks. -/
def handleOpen (input : Ptr) : SolanaM Unit := do
  let (n, crec, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 2) Err.invalidInstructionData
  let opener     ← AccountView.nextCursor crec
  let percProg   ← AccountView.nextCursor opener
  let custPda    ← AccountView.nextCursor percProg
  let dex        ← AccountView.nextCursor custPda
  let portfolio  ← AccountView.nextCursor dex
  let nftMint    ← AccountView.nextCursor portfolio
  let openerTok  ← AccountView.nextCursor nftMint
  let tokProg    ← AccountView.nextCursor openerTok
  let cfg        ← AccountView.nextCursor tokProg
  requireNonDup crec; requireNonDup opener; requireNonDup percProg; requireNonDup custPda
  requireNonDup dex; requireNonDup portfolio; requireNonDup nftMint; requireNonDup openerTok
  requireNonDup tokProg; requireNonDup cfg
  -- crec: fresh, program-owned, signs its own init (against a 2-tx hijack; specs/README.md, RM:663-667)
  SolanaM.require (← AccountView.isSigner crec) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable crec) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr crec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen crec) == RecOff.size) Err.invalidAccountData
  requireFunded crec
  SolanaM.require ((← loadU32 (AccountView.dataPtr crec) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner opener) Err.missingRequiredSignature
  -- Core: v2 compares percProg and dex with the singleton cfg (Toly's certified Core on this cluster, our canonical Dex).
  -- Another Core is refused 980 and a foreign Dex 981 (council lean-custody-r1 finding 2; spec: Open checks).
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) CErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) CErr.dexMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) CErr.progMismatch
  checkCoreDex dex percProg
  -- PDA: exact derivation, and not a top-level signer (984)
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (!(← AccountView.isSigner custPda)) CErr.badPda
  verifyPda3 TAG_CUST (AccountView.keyPtr crec) bump progId (AccountView.keyPtr custPda) CErr.badPda
  -- NFT mint and the opener's token account
  checkTokenProg tokProg
  checkFreshNftMint nftMint tokProg custPda
  checkFreshNftTokAcct openerTok nftMint tokProg
  requireKeyEq (AccountView.dataPtr openerTok + 32) (AccountView.keyPtr opener) CErr.badTokenAcct

  -- 1. Core Op 5: custPda becomes the portfolio owner (Core checks the portfolio is fresh, Core-owned, right size).
  requireFunded portfolio   -- #392: a 0-lamport portfolio is deleted after this tx, the funds and the NFT stay frozen behind crec
  cpiInitPortfolio percProg dex portfolio custPda (AccountView.keyPtr crec) bump
  let fData := AccountView.dataPtr portfolio
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) CErr.birthMismatch
  requireKeyEq (fData + PflOff.owner) (AccountView.keyPtr custPda) CErr.birthMismatch
  requireKeyEq (fData + PflOff.dex) (AccountView.keyPtr dex) CErr.birthMismatch
  -- 2. NFT: MintTo 1, freeze the opener's account (spec: Frozen NFT), remove the mint authority (N3)
  tokenMintToSigned tokProg nftMint openerTok custPda 1 TAG_CUST (AccountView.keyPtr crec) bump
  cpiFreezeThaw tokProg openerTok nftMint custPda 10 (AccountView.keyPtr crec) bump
  cpiRevokeMintAuth tokProg nftMint custPda (AccountView.keyPtr crec) bump
  checkFinalNftMint nftMint openerTok custPda

  let slot ← getSlot
  let rData := AccountView.dataPtr crec
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_CREC
  storeU8  rData RecOff.bump bump
  pubkeyCopy (rData + RecOff.percProg)  (AccountView.keyPtr percProg)
  pubkeyCopy (rData + RecOff.dex)       (AccountView.keyPtr dex)
  pubkeyCopy (rData + RecOff.portfolio) (AccountView.keyPtr portfolio)
  pubkeyCopy (rData + RecOff.nftMint)   (AccountView.keyPtr nftMint)
  storeU64 rData RecOff.createdSlot slot
  log64 EVT_OPEN slot 0 0 0

/-- Op 1 (`Withdraw`): the holder withdraws collateral to a token account `destTok` of their choice. Custody checks the holder
    (`withdraw_requires_holder`) and the trailing-account count (spec: Trailing accounts).
    Accounts (11 + ≤8 markets): prefix(5), `5. dex (W)`, `6. pfl (W)`, `7. destTok (W)`, `8. mint`, `9. vaultPda (W)`,
    `10. tokProg`, then the freshness-witness markets. Ix data (9 B): `[1, amount:u64]`. -/
def handleWithdraw (input : Ptr) : SolanaM Unit := do
  let (n, crec, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && n <= 27 && ix.len >= 9) Err.invalidInstructionData
  let holder    ← AccountView.nextCursor crec
  let holderTok ← AccountView.nextCursor holder
  let percProg  ← AccountView.nextCursor holderTok
  let custPda   ← AccountView.nextCursor percProg
  let dex       ← AccountView.nextCursor custPda
  let pfl       ← AccountView.nextCursor dex
  let destTok   ← AccountView.nextCursor pfl
  let mint      ← AccountView.nextCursor destTok
  let vaultPda  ← AccountView.nextCursor mint
  let tokProg   ← AccountView.nextCursor vaultPda
  checkHolder crec holder holderTok percProg custPda progId
  requireNonDup dex; requireNonDup pfl; requireNonDup destTok; requireNonDup mint
  requireNonDup vaultPda; requireNonDup tokProg
  let rData := AccountView.dataPtr crec
  requireKeyEq (AccountView.keyPtr dex) (rData + RecOff.dex) CErr.dexMismatch
  requireKeyEq (AccountView.keyPtr pfl) (rData + RecOff.portfolio) CErr.pflMismatch
  let trailStart ← if n > 11 then AccountView.nextCursor tokProg else pure 0
  let amount ← loadU64 ix.ptr 1
  cpiWithdraw percProg dex pfl custPda destTok mint vaultPda tokProg trailStart (n - 11) amount
    (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  log64 EVT_WITHDRAW amount 0 0 0

/-- Op 2 (`Trade`): bilateral Core trade where the custody portfolio is one side and `otherOwner` signs at top level.
    Accounts (10 + 0 to 8 markets): prefix(5), `5. dex (W)`, `6. mkt (W)`, `7. custPfl (W)`, `8. otherPfl (W)`,
    `9. otherOwner (S)`, then freshness-witness markets. Ix data: `[2, side, <Core Op 11 data after its opcode>]`
    with `side = 0` custody long, `1` custody short (Core data: `[mode, qty:u64, execPrice:u64?]`). -/
def handleTrade (input : Ptr) : SolanaM Unit := do
  let (n, crec, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && n <= 26 && ix.len >= 11) Err.invalidInstructionData
  let holder     ← AccountView.nextCursor crec
  let holderTok  ← AccountView.nextCursor holder
  let percProg   ← AccountView.nextCursor holderTok
  let custPda    ← AccountView.nextCursor percProg
  let dex        ← AccountView.nextCursor custPda
  let mkt        ← AccountView.nextCursor dex
  let custPfl    ← AccountView.nextCursor mkt
  let otherPfl   ← AccountView.nextCursor custPfl
  let otherOwner ← AccountView.nextCursor otherPfl
  checkHolder crec holder holderTok percProg custPda progId
  requireNonDup dex; requireNonDup mkt; requireNonDup custPfl; requireNonDup otherPfl
  requireNonDup otherOwner
  let side ← loadU8 ix.ptr 1
  SolanaM.require (side <= 1) CErr.badSide
  let sideW := side.toUInt64 -- repin: widen before the `if` joins (strict replay rejects UInt8.toUInt64 on a join-carried UInt8)
  SolanaM.require (← AccountView.isSigner otherOwner) Err.missingRequiredSignature
  let rData := AccountView.dataPtr crec
  requireKeyEq (AccountView.keyPtr dex) (rData + RecOff.dex) CErr.dexMismatch
  requireKeyEq (AccountView.keyPtr custPfl) (rData + RecOff.portfolio) CErr.pflMismatch
  let trailStart ← if n > 10 then AccountView.nextCursor otherOwner else pure 0
  -- repin: one call site (was an if/else with two cpiTrade calls whose two inlined stackAlloc sites strict replay's layout check rejects)
  let custLong := side == 0
  let pflA := if custLong then custPfl else otherPfl
  let ownA := if custLong then custPda else otherOwner
  let pflB := if custLong then otherPfl else custPfl
  let ownB := if custLong then otherOwner else custPda
  cpiTrade percProg dex mkt pflA ownA pflB ownB ix.ptr ix.len trailStart (n - 10)
    (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  log64 EVT_TRADE sideW 0 0 0

/-- Op 3 (`TradeWithMatcher`): the custody portfolio is the taker against an LP portfolio's bound matcher.
    Accounts (10 + ≤8): prefix(5), `5. dex (W)`, `6. custPfl (W)`, `7. lpPfl (W)`, `8. matcherProg`, `9. matcherCtx (W)`,
    then the market list and optional extra account in Core Op 23's order (spec: Trailing accounts). Ix data: `[3, <Op 23 data after its opcode>]`. -/
def handleTradeWithMatcher (input : Ptr) : SolanaM Unit := do
  let (n, crec, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && n <= 26 && ix.len >= 2) Err.invalidInstructionData
  let holder      ← AccountView.nextCursor crec
  let holderTok   ← AccountView.nextCursor holder
  let percProg    ← AccountView.nextCursor holderTok
  let custPda     ← AccountView.nextCursor percProg
  let dex         ← AccountView.nextCursor custPda
  let custPfl     ← AccountView.nextCursor dex
  let lpPfl       ← AccountView.nextCursor custPfl
  let matcherProg ← AccountView.nextCursor lpPfl
  let matcherCtx  ← AccountView.nextCursor matcherProg
  checkHolder crec holder holderTok percProg custPda progId
  requireNonDup dex; requireNonDup custPfl; requireNonDup lpPfl; requireNonDup matcherProg
  requireNonDup matcherCtx
  let rData := AccountView.dataPtr crec
  requireKeyEq (AccountView.keyPtr dex) (rData + RecOff.dex) CErr.dexMismatch
  requireKeyEq (AccountView.keyPtr custPfl) (rData + RecOff.portfolio) CErr.pflMismatch
  let trailStart ← if n > 10 then AccountView.nextCursor matcherCtx else pure 0
  cpiTwm percProg dex custPfl custPda lpPfl matcherProg matcherCtx ix.ptr ix.len trailStart (n - 10)
    (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  log64 EVT_TWM 0 0 0 0

/-- Op 4 (`SetMatcher`): bind (`matcherCtx` passed) or clear (not passed) the custody portfolio's LP matcher.
    Accounts (6 or 7): prefix(5), `5. pfl (W)`, `6. matcherCtx`?. Ix data: `[4]`. -/
def handleSetMatcher (input : Ptr) : SolanaM Unit := do
  let (n, crec, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6 && n <= 7 && ix.len >= 1) Err.invalidInstructionData
  let holder    ← AccountView.nextCursor crec
  let holderTok ← AccountView.nextCursor holder
  let percProg  ← AccountView.nextCursor holderTok
  let custPda   ← AccountView.nextCursor percProg
  let pfl       ← AccountView.nextCursor custPda
  checkHolder crec holder holderTok percProg custPda progId
  requireNonDup pfl
  let rData := AccountView.dataPtr crec
  requireKeyEq (AccountView.keyPtr pfl) (rData + RecOff.portfolio) CErr.pflMismatch
  let doBind := n == 7
  if doBind then
    let matcherCtx ← AccountView.nextCursor pfl
    requireNonDup matcherCtx
    requireFunded matcherCtx   -- #392: the bound context must still exist after this tx
    cpiBindMatcher percProg pfl custPda matcherCtx (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  else
    cpiClearMatcher percProg pfl custPda (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  log64 EVT_SETMATCH (if doBind then 1 else 0) 0 0 0

/-- Op 5 (`Close`): Core closes the (flat, empty) portfolio and refunds its rent to the holder, the NFT is thawed, burned,
    its token account closed to the holder (v2), and `crec` is closed to the holder. Accounts (8): prefix(5) with `holder (S,W)` and `holderTok (W)`, `5. pfl (W)`,
    `6. nftMint (W)`, `7. tokProg`; `crec` writable. Ix data: `[5]`. -/
def handleClose (input : Ptr) : SolanaM Unit := do
  let (n, crec, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 8 && ix.len >= 1) Err.invalidInstructionData
  let holder    ← AccountView.nextCursor crec
  let holderTok ← AccountView.nextCursor holder
  let percProg  ← AccountView.nextCursor holderTok
  let custPda   ← AccountView.nextCursor percProg
  let pfl       ← AccountView.nextCursor custPda
  let nftMint   ← AccountView.nextCursor pfl
  let tokProg   ← AccountView.nextCursor nftMint
  checkHolder crec holder holderTok percProg custPda progId
  requireNonDup pfl; requireNonDup nftMint; requireNonDup tokProg
  SolanaM.require (← AccountView.isWritable crec) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable holder) Err.invalidAccountData
  let rData := AccountView.dataPtr crec
  requireKeyEq (AccountView.keyPtr pfl) (rData + RecOff.portfolio) CErr.pflMismatch
  requireKeyEq (AccountView.keyPtr nftMint) (rData + RecOff.nftMint) CErr.mintMismatch
  checkTokenProg tokProg
  -- N4: Core CloseAccount checks the portfolio is empty (SimpleOps.lean:322-328) (spec: N4, Close).
  let bump ← loadU8 rData RecOff.bump
  cpiClosePortfolio percProg pfl custPda holder (AccountView.keyPtr crec) bump
  -- v2: the NFT account is frozen; thaw it, burn the NFT, close the empty account (its rent to the holder)
  cpiFreezeThaw tokProg holderTok nftMint custPda 11 (AccountView.keyPtr crec) bump
  tokenBurn tokProg holderTok nftMint holder 1
  cpiCloseTokAcct tokProg holderTok holder holder
  -- close crec: lamports to the holder, tombstone (against same-tx revival, like Core's MAGIC_CLOSED)
  let recLam ← AccountView.lamports crec
  let hLam ← AccountView.lamports holder
  AccountView.setLamports holder (← checkedAdd64 hLam recLam)
  AccountView.setLamports crec 0
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_CLOSED
  log64 EVT_CLOSE 0 0 0 0

/-- Op 6 (`InitConfig`, v2): create the singleton config `cfg = PDA["pccf", bump]` pinning the Core program id and the
    canonical Dex. The upgrade authority is read from this program's ProgramData account (spec: Accounts); the creation needs a
    system-owned empty account at the PDA.
    Accounts (7): `0. cfg (W)`, `1. authority (S, W)` payer, `2. selfProg` (this program's account),
    `3. programData`, `4. percProg`, `5. dex`, `6. sysProg`. Ix data: `[6, bump]`. -/
def handleInitConfig (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 2) Err.invalidInstructionData
  let authority ← AccountView.nextCursor cfg
  let selfProg  ← AccountView.nextCursor authority
  let progData  ← AccountView.nextCursor selfProg
  let percProg  ← AccountView.nextCursor progData
  let dex       ← AccountView.nextCursor percProg
  let sysProg   ← AccountView.nextCursor dex
  requireNonDup cfg; requireNonDup authority; requireNonDup selfProg; requireNonDup progData
  requireNonDup percProg; requireNonDup dex; requireNonDup sysProg
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable authority) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isSigner cfg)) CErr.badCfg
  -- the upgrade authority: selfProg = this program (upgradeable loader `Program { programdata }`), progData = its
  -- `ProgramData { slot, Some(upgradeAuthority) }`, and that authority signed.
  requireKeyEq (AccountView.keyPtr selfProg) progId CErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr selfProg)) CErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen selfProg) >= 36) CErr.notUpgradeAuth
  let spData := AccountView.dataPtr selfProg
  SolanaM.require ((← loadU32 spData 0) == 2) CErr.notUpgradeAuth
  SolanaM.require (← key4Eq (spData + 4) (AccountView.keyPtr progData)) CErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr progData)) CErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen progData) >= 45) CErr.notUpgradeAuth
  let pdData := AccountView.dataPtr progData
  SolanaM.require ((← loadU32 pdData 0) == 3 && (← loadU8 pdData 12) == 1) CErr.notUpgradeAuth
  SolanaM.require (← keyAtEq (pdData + 13) (AccountView.keyPtr authority)) CErr.notUpgradeAuth
  -- the pins
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) CErr.progMismatch
  SolanaM.require (← AccountView.isExecutable percProg) CErr.progMismatch
  checkCoreDex dex percProg
  -- one-shot creation (IM:453-461 pattern): top up rent, then PDA-signed Allocate + Assign. The runtime derives the
  -- PDA from the seeds, so a cfg key that is not PDA["pccf", bump] fails the signed CPIs.
  SolanaM.require ((← AccountView.dataLen cfg) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  let bump ← loadU8 ix.ptr 1
  -- v3: the key is compared with the canonical PDA and the ix bump with the canonical bump
  requireCanonicalCfgBump cfg progId bump -- repin: was `SolanaM.require ((← requireCanonicalCfg cfg progId) == bump) CErr.badCfg`
  let curLam ← AccountView.lamports cfg
  if curLam < CFG_RENT then
    systemTransfer sysProg authority cfg (CFG_RENT - curLam)
  cpiAllocCfg sysProg cfg bump
  cpiAssignCfg sysProg cfg progId bump
  let slot ← getSlot
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_CCFG
  storeU8  cData CfgOff.bump bump
  pubkeyCopy (cData + CfgOff.percProg) (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)      (AccountView.keyPtr dex)
  storeU64 cData CfgOff.createdSlot slot
  log64 EVT_CONFIG slot 0 0 0

/-- The Op 7 sale commitment (v4, council lean-custody-r3 finding 1, replacing the v3 field guard that ignored locked margin,
    posPnl and leg identity). `snapPtr` points at 32 bytes of instruction data: refuse (993) unless
    `sha256(pfl.key ‖ pfl.data[0..976])` equals them. The hash input is the 976 B Core portfolio account (header: capital,
    totalLockedMm, totalMm, totalIm, matcherCtx, ...; the 8 leg slots: active, side, market, rawBasis, entryK, posPnl, cached
    margins, lastRefreshSlot, lockedMm). Rows: spec: Priced sale, Sale commitment checks. -/
@[noinline] def checkSaleSnapshot (pfl : AccountView) (snapPtr : Ptr) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen pfl) == PflOff.size) CErr.pflMismatch
  let buf ← stackAlloc 72
  let vec := buf + 40
  storeU64 vec 0  (AccountView.keyPtr pfl);  storeU64 vec 8  32
  storeU64 vec 16 (AccountView.dataPtr pfl); storeU64 vec 24 PflOff.size
  let rc ← sysSha256 vec 2 buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← keyAtEq snapPtr buf) CErr.snapshotMismatch

/-- v4 (council lean-custody-r3 finding 2): refuse (995) unless Op 7 is the last top-level instruction of its transaction.
    The buyer (destOwner) co-signs the whole transaction, and once Op 7 has run the buyer is the holder; a later instruction
    of the same transaction could otherwise use the buyer's signature as a holder signature (e.g. a custody Withdraw to the
    seller's account; spec: Sale commitment checks). `ixSysvar` is checked to be the Instructions sysvar
    (`Sysvar1nstructions1…`): its first u16 is the number of top-level instructions and its last u16 the index of
    the one running now. Uses byte loads. -/
@[noinline] def requireLastInstruction (ixSysvar : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr ixSysvar
  SolanaM.require ((← loadU64 k 0) == IXS_W0 && (← loadU64 k 8) == IXS_W1 &&
                   (← loadU64 k 16) == IXS_W2 && (← loadU64 k 24) == IXS_W3) CErr.notLastIx
  let len ← AccountView.dataLen ixSysvar
  SolanaM.require (len >= 4) CErr.notLastIx
  let d := AccountView.dataPtr ixSysvar
  let num := (← loadU8 d 0).toUInt64 + (← loadU8 d 1).toUInt64 * 256
  let cur := (← loadU8 d (len - 2)).toUInt64 + (← loadU8 d (len - 1)).toUInt64 * 256
  SolanaM.require (cur + 1 == num) CErr.notLastIx

/-- Little-endian u16 at `d + k` (byte loads). -/
def loadU16b (d : Ptr) (k : UInt64) : SolanaM UInt64 := do
  return (← loadU8 d k).toUInt64 + (← loadU8 d (k + 1)).toUInt64 * 256

/-- v5 (council lean-custody-r4 finding 1): refuse (995) unless Op 7 runs directly at the top level, not inside a CPI from
    another program. `requireLastInstruction` by itself checks the top-level index, so a seller's wrapper program sent as the
    last top-level instruction could CPI Op 7 and then, in the same wrapper call, CPI a custody Withdraw with the buyer's (now
    holder's) signature. Here the current top-level instruction, read from the Instructions sysvar (already checked to be the
    real sysvar and the last instruction), is compared with this instruction: program id equal to this program, and sha256
    of the data bytes equal. Rows: spec: Sale commitment checks. Custody's Op 7 CPIs Core Op 22 and SPL Token (code read).
    Sysvar layout (Agave `construct_instructions_data`): u16 count, u16 offsets[count], per instruction u16 nAccounts,
    nAccounts x (u8 flags, 32 B key), 32 B program id, u16 data length, data; then u16 current index.
    ASSUMPTION (council lean-custody-r5 note; Agave code read, no row): the u16 offsets are exact for Agave's instructions
    sysvar. Agave 4.0 and later reject offsets above u16, and a 1232 B transaction yields a sysvar far below 64 KB, so the older
    `as u16` truncation of `construct_instructions_data` is not reached. -/
@[noinline] def requireTopLevelSelf (ixSysvar : AccountView) (progId : Ptr) (ix : LeanSVM.ByteSlice) : SolanaM Unit := do
  let len ← AccountView.dataLen ixSysvar
  let d := AccountView.dataPtr ixSysvar
  SolanaM.require (len >= 4) CErr.notLastIx
  let num ← loadU16b d 0
  let cur ← loadU16b d (len - 2)
  SolanaM.require (cur < num && 2 + 2 * num + 2 <= len) CErr.notLastIx
  let off ← loadU16b d (2 + 2 * cur)
  SolanaM.require (off + 2 <= len) CErr.notLastIx
  let nAcc ← loadU16b d off
  let p := off + 2 + 33 * nAcc
  SolanaM.require (p + 34 <= len) CErr.notLastIx
  SolanaM.require (← keyAtEq (d + p) progId) CErr.notLastIx
  let dlen ← loadU16b d (p + 32)
  SolanaM.require (dlen == ix.len && p + 34 + dlen <= len) CErr.notLastIx
  let buf ← stackAlloc 96
  let vec := buf + 64
  storeU64 vec 0 (d + p + 34); storeU64 vec 8 dlen
  let rc1 ← sysSha256 vec 1 buf
  SolanaM.require (rc1 == 0) Err.invalidAccountData
  storeU64 vec 0 ix.ptr; storeU64 vec 8 ix.len
  let rc2 ← sysSha256 vec 1 (buf + 32)
  SolanaM.require (rc2 == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq buf (buf + 32)) CErr.notLastIx

/-- v7 (council lean-custody-r6 #6): the mark bound as a pure predicate. `markWithin_iff` (PositionCustodyVerify):
    `markWithin n c b = true ↔ (n.toNat ≤ c.toNat + b.toNat ∧ c.toNat ≤ n.toNat + b.toNat)`. -/
def markWithin (markNow markC bound : UInt64) : Bool :=
  (if markNow >= markC then markNow - markC else markC - markNow) <= bound

/-- v6/v7: refuse (997) unless the market's markPrice (`md + MktOff.markPrice`) is within the bound at `acc + 16` (the Op 7
    `maxMarkMove`) of the committed mark at `c + 9`. Does not write; `checkMarkBound_ok` / `checkMarkBound_refuses` (Verify). -/
@[noinline] def checkMarkBound (md c acc : Ptr) : SolanaM Unit := do
  let markNow ← loadU64 md MktOff.markPrice
  let markC ← loadU64 c 9
  SolanaM.require (markWithin markNow markC (← loadU64 acc 16)) CErr.valueDrift

/-- `2^64 - 1`: "unbounded" for `maxValueDrop` / `maxMarkMove`, and the saturation value of the K-drop sum (v7). -/
def U64_MAX : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- v7 (council lean-custody-r6 #5): saturating add (`U64_MAX` instead of wrapping or failing). -/
def satAdd64 (a b : UInt64) : UInt64 := if a > U64_MAX - b then U64_MAX else a + b

/-- v7: high 64 bits of the 128-bit product `a * b` (the limb split of LeanSVM `mulDiv128Slow`). The guard for
    `mulDiv64Ceil a b d`: when `mulHi64 a b < d - 1`, `a * b < (d - 1) * 2^64`, so the ceiling quotient is below 2^64 - 1
    (arithmetic, not a theorem here). `tests/CustodyArithSim.lean` (run by `ci/check-custody-elf.sh`) compares `mulHi64` and
    the leg cost with exact Nat math over an extremes grid and 200,000 random pairs. -/
def mulHi64 (a b : UInt64) : UInt64 :=
  let m : UInt64 := 0xFFFFFFFF
  let p0 := (a &&& m) * (b &&& m)
  let p1 := (a &&& m) * (b >>> 32)
  let p2 := (a >>> 32) * (b &&& m)
  let p3 := (a >>> 32) * (b >>> 32)
  let mid := (p0 >>> 32) + (p1 &&& m) + (p2 &&& m)
  p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

-- repin: lean-svm's strict replay does not certify `mulDiv64Ceil` when `mulDiv64` (and its `stackAlloc`) is inlined into it,
-- which happens when `mulDiv64Ceil` is the sole user of `mulDiv64` in the program (as here). `mulDiv64C` is the library
-- `mulDiv64` behind a `@[noinline]` boundary and `mulDiv64CeilC` is the body of `LeanSVM.Math.mulDiv64Ceil` copied
-- line for line with that one call replaced by `mulDiv64C` (same value, same error codes, same order).
@[noinline] def mulDiv64C (a b denom : UInt64) : SolanaM UInt64 := mulDiv64 a b denom
def mulDiv64CeilC (a b denom : UInt64) : SolanaM UInt64 := do
  SolanaM.require (denom != 0) Err.arithmeticOverflow
  if a == 0 || b == 0 then
    return 0
  let q ← mulDiv64C a b denom
  if (a ||| b) <= 0xFFFFFFFF then
    if (a * b) % denom == 0 then return q
    else checkedAdd64 q 1
  else
    if q * denom == a * b then return q
    else checkedAdd64 q 1

/-- v5: one active leg's value check. `mkt` is checked to be the leg's own Core market (key == `leg.market`, owner
    `percProg`, 464 B, magic) (996); its status against the committed status byte (997); v6: its markPrice against
    `maxMarkMove` (`acc + 16`) around the committed mark (`checkMarkBound`, 997). If the leg-side K index fell below the
    committed one, the cost `ceil(rawBasis * (kCommitted - kNow) / (POS_SCALE * K_SCALE))` (Core's settle-loss formula,
    `Kernels.settleAndRefreshLeg`) is added to the running total at `acc + 8`. v7 (council lean-custody-r6 #5): a leg cost
    past u64 counts as `U64_MAX`, and the total saturates at `U64_MAX` (`satAdd64`). `acc + 0` counts the commitments used.
    This function does not compare the total with `maxValueDrop`; `checkSaleValue` does. `checkLegValue_checks` (Verify)
    states its conjuncts (spec: Sale value check, Saturation). -/
@[noinline] def checkLegValue (lp : Ptr) (percProg mkt : AccountView) (cbase acc : Ptr) (nLegs : UInt64) : SolanaM Unit := do
  let j ← loadU64 acc 0
  SolanaM.require (j < nLegs) CErr.badParams
  requireNonDup mkt
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (lp + LegOff.market)) CErr.legMarketMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) CErr.legMarketMismatch
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) CErr.legMarketMismatch
  let md := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 md MktOff.magic) == MAGIC_MARKET) CErr.legMarketMismatch
  let c := cbase + j * XFER_LEG_LEN
  SolanaM.require ((← loadU8 md MktOff.status) == (← loadU8 c 8)) CErr.valueDrift
  checkMarkBound md c acc
  let side ← loadU8 lp LegOff.side
  let kNow ← loadU64 md (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
  let kc ← loadU64 c 0
  if kNow < kc then
    let rb ← loadU64 lp LegOff.rawBasis
    -- v7 (council lean-custody-r6 #5): saturate instead of failing with a generic overflow error
    let l ← if mulHi64 rb (kc - kNow) < POS_SCALE * K_SCALE - 1 then mulDiv64CeilC rb (kc - kNow) (POS_SCALE * K_SCALE) else pure U64_MAX -- repin: was mulDiv64Ceil
    storeU64 acc 8 (satAdd64 (← loadU64 acc 8) l)
  storeU64 acc 0 (j + 1)

/-- v5: walk the 8 leg slots in order; each ACTIVE leg uses the next commitment and the next market account. -/
def saleValueLoop (lp0 : Ptr) (percProg cur : AccountView) (cbase acc : Ptr) (i nLegs : UInt64) : SolanaM Unit := do
  if _h : i < 8 then
    let lp := lp0 + i * PflOff.legStride
    let active := (← loadU8 lp LegOff.active) != 0
    if active then checkLegValue lp percProg cur cbase acc nLegs
    let used ← loadU64 acc 0
    let next ← if active && used < nLegs then AccountView.nextCursor cur else pure cur
    saleValueLoop lp0 percProg next cbase acc (i + 1) nLegs
termination_by (8 - i.toNat)
decreasing_by
  have hlt : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- v5 (council lean-custody-r4 finding 2): the sale commits value as well as state. The snapshot fixes the portfolio
    bytes, but a leg's worth also depends on its market: Core moves the side index K with each mark-price step and each
    funding payment, netted in one `applySidePay` (`handleUpdateOracle`, SimpleOps:199-257), and a leg's unrealised PnL is
    `rawBasis * (K - entryK) / (POS_SCALE * K_SCALE)`. A seller who is a leg market's oracle authority could move the price
    between the buyer's check and the landing (spec: Sale value check). Op 7 carries one `(kSide, status, markPrice)`
    commitment per active leg (slot order), and the accounts after the Instructions sysvar are those legs' markets.
    The refusals are 987 (count), 996 (market), 997 (status, mark bound, summed K-drop cost above `maxValueDrop`, the u64 at
    data offset 41); rows: spec: Sale commitment checks, Sale value check. Why the mark as well as K: a step whose funding
    offsets the price move leaves K unchanged while the mark moves (spec: Sale value check). `lastOracleSlot` is not committed: it gates
    staleness, not PnL (code read), and committing it would fail a sale that a no-op oracle ping touched.
    The limits of the commitment (what it leaves open) are listed once, in
    spec: Disclosed residuals.
    What no theorem covers, and the rows: spec: Sale value check. -/
@[noinline] def checkSaleValue (pfl percProg firstMkt : AccountView) (ix : LeanSVM.ByteSlice) (nLegs : UInt64) : SolanaM Unit := do
  let acc ← stackAlloc 24
  storeU64 acc 0 0; storeU64 acc 8 0; storeU64 acc 16 (← loadU64 ix.ptr 49)
  saleValueLoop (AccountView.dataPtr pfl + PflOff.headerSize) percProg firstMkt (ix.ptr + XFER_BASE_LEN) acc 0 nLegs
  SolanaM.require ((← loadU64 acc 0) == nLegs) CErr.badParams
  SolanaM.require ((← loadU64 acc 8) <= (← loadU64 ix.ptr 41)) CErr.valueDrift

/-- v7 (council lean-custody-r6 #4): GIFT MODE. Op 7 data of 57 bytes (zero leg commitments) whose snapshot is 32 zero
    bytes and whose `maxValueDrop` and `maxMarkMove` are both `U64_MAX`: the receiver (destOwner, who signs) takes the
    position as it is at landing. For a gift or a move to one's own other key. A priced sale commits a real sha256 (32 zero
    bytes with probability 2^-256). What is not a gift: spec: Gift. -/
def giftMode (len s0 s1 s2 s3 maxDrop maxMark : UInt64) : Bool :=
  len == XFER_BASE_LEN && s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && maxDrop == U64_MAX && maxMark == U64_MAX

/-- v7: read the gift-mode fields of the Op 7 data (byte loads at fixed offsets < 57; `xferLenOk` already holds). -/
@[noinline] def isGift (ix : LeanSVM.ByteSlice) : SolanaM Bool := do
  return giftMode ix.len (← loadU64 ix.ptr 1) (← loadU64 ix.ptr 9) (← loadU64 ix.ptr 17) (← loadU64 ix.ptr 25)
    (← loadU64 ix.ptr 41) (← loadU64 ix.ptr 49)

/-- v4-v7: the sale commitment. For a gift (`giftMode`) it returns at once (`checkSaleCommit_ok`, gift case: `t = s`).
    Rows: spec: Gift. Otherwise it
    runs the snapshot check (993, `checkSaleSnapshot`) and then the per-leg value check (987 / 996 / 997, `checkSaleValue`)
    over the markets that follow the Instructions sysvar. -/
def checkSaleCommit (pfl percProg ixSysvar : AccountView) (ix : LeanSVM.ByteSlice) (nLegs : UInt64) : SolanaM Unit := do
  if (← isGift ix) then return
  checkSaleSnapshot pfl (ix.ptr + 1)
  -- v5: the leg markets follow the Instructions sysvar (zero markets for zero active legs)
  let firstMkt ← if nLegs > 0 then AccountView.nextCursor ixSysvar else pure ixSysvar
  checkSaleValue pfl percProg firstMkt ix nLegs

/-- v4: the sale deadline. `Clock.slot <= deadlineSlot` (the u64 at data offset 33), else 994. (spec: Sale commitment checks, Gift). -/
def requireBeforeDeadline (ix : LeanSVM.ByteSlice) : SolanaM Unit := do
  SolanaM.require ((← getSlot) <= (← loadU64 ix.ptr 33)) CErr.saleExpired

/-- v4 (council lean-custody-r3 finding 4): read-back after the Op 22 clear CPI: the portfolio's 32-byte `matcherCtx` is zero. -/
def requireMatcherCleared (pfl : AccountView) : SolanaM Unit := do
  let d := AccountView.dataPtr pfl
  SolanaM.require ((← loadU64 d PflOff.matcherCtx) == 0 && (← loadU64 d (PflOff.matcherCtx + 8)) == 0 &&
                   (← loadU64 d (PflOff.matcherCtx + 16)) == 0 && (← loadU64 d (PflOff.matcherCtx + 24)) == 0) CErr.birthMismatch

/-- Op 7 (`Transfer`, v2): the custody op that moves the position NFT. Plain SPL moves of the frozen NFT account: spec: Frozen NFT. Steps, in order (theorem `transfer_clears_binding`, statement in Verify):
    (1) clear the custody portfolio's Core matcher binding (Op 22 without a ctx) and read `matcherCtx` back as zero
    (council lean-custody-r1 finding 1); (2) thaw `holderTok`; (3) move the NFT to `destTok` (holder signs); (4) freeze
    `destTok`. After a sale: spec: Sale binding. `destTok` is a fresh NFT-mint token account owned by `destOwner`, who signs
    (spec: Op 7 destination and data).
    Accounts (11 + n, v5): prefix(5) with `holderTok (W)`, `5. pfl (W)`, `6. nftMint`, `7. destTok (W)`, `8. tokProg`,
    `9. destOwner (S)` (v3: the destination token account's owner, who signs), `10. ixSysvar` (v4: the Instructions sysvar),
    `11..` (v5) the Core market of each active leg, in leg-slot order.
    Ix data (v6): `[7, snapshot:[u8;32], deadlineSlot:u64, maxValueDrop:u64, maxMarkMove:u64]` + one
    `(kSide:u64, status:u8, markPrice:u64)` per active leg (57 + 17n B, n from 0 to 8). The data lengths refused: spec: Op 7 destination and data. Before the NFT moves: last top-level and
    top-level self (995), the deadline (994), and the commitment (`checkSaleCommit`: 993 / 987 / 996 / 997; spec: Priced sale, Sale value check). A buyer
    should co-sign a sale whose snapshot is the hash of the bytes they checked and whose K/status/mark are the ones they
    priced. v7: a gift or a move to one's own other key uses GIFT MODE (zero snapshot, both bounds 2^64-1, 57 B; spec: Gift). -/
def handleTransfer (input : Ptr) : SolanaM Unit := do
  let (n, crec, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 1) Err.invalidInstructionData
  let holder    ← AccountView.nextCursor crec
  let holderTok ← AccountView.nextCursor holder
  let percProg  ← AccountView.nextCursor holderTok
  let custPda   ← AccountView.nextCursor percProg
  let pfl       ← AccountView.nextCursor custPda
  let nftMint   ← AccountView.nextCursor pfl
  let destTok   ← AccountView.nextCursor nftMint
  let tokProg   ← AccountView.nextCursor destTok
  let destOwner ← AccountView.nextCursor tokProg
  let ixSysvar  ← AccountView.nextCursor destOwner
  checkHolder crec holder holderTok percProg custPda progId
  requireNonDup pfl; requireNonDup nftMint; requireNonDup destTok; requireNonDup tokProg; requireNonDup destOwner
  requireNonDup ixSysvar
  let rData := AccountView.dataPtr crec
  requireKeyEq (AccountView.keyPtr pfl) (rData + RecOff.portfolio) CErr.pflMismatch
  requireKeyEq (AccountView.keyPtr nftMint) (rData + RecOff.nftMint) CErr.mintMismatch
  checkTokenProg tokProg
  checkFreshNftTokAcct destTok nftMint tokProg
  -- v3 (council lean-custody-r2 finding 2): destOwner signs this transaction and is the destination account's token owner
  -- (spec: Op 7 destination and data).
  SolanaM.require (← AccountView.isSigner destOwner) Err.missingRequiredSignature
  requireKeyEq (AccountView.dataPtr destTok + 32) (AccountView.keyPtr destOwner) CErr.badTokenAcct
  -- v4 (council lean-custody-r3): the required sale commitment, checked on the portfolio as it is now (after the earlier
  -- instructions of the same transaction), before the NFT moves.
  SolanaM.require (xferLenOk ix.len) CErr.badParams
  let nLegs := (ix.len - XFER_BASE_LEN) / XFER_LEG_LEN
  SolanaM.require (n >= 11 + nLegs) Err.invalidInstructionData
  requireLastInstruction ixSysvar
  requireTopLevelSelf ixSysvar progId ix
  requireBeforeDeadline ix
  checkSaleCommit pfl percProg ixSysvar ix nLegs
  let bump ← loadU8 rData RecOff.bump
  cpiClearMatcher percProg pfl custPda (AccountView.keyPtr crec) bump
  requireMatcherCleared pfl
  cpiFreezeThaw tokProg holderTok nftMint custPda 11 (AccountView.keyPtr crec) bump
  tokenTransferChecked tokProg holderTok nftMint destTok holder 1 0
  cpiFreezeThaw tokProg destTok nftMint custPda 10 (AccountView.keyPtr crec) bump
  log64 EVT_TRANSFER 0 0 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleOpen input
  else if op == 1 then handleWithdraw input
  else if op == 2 then handleTrade input
  else if op == 3 then handleTradeWithMatcher input
  else if op == 4 then handleSetMatcher input
  else if op == 5 then handleClose input
  else if op == 6 then handleInitConfig input
  else if op == 7 then handleTransfer input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.PositionCustody
