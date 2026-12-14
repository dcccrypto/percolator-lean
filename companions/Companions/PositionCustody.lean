/-
  Companions.PositionCustody
  Position NFTs over UNMODIFIED Toly Core (`percolator-lean` d8dee78): a Core portfolio is owned
  by a PDA of this program from creation, and whoever holds the position NFT controls it.

  Why custody must own the portfolio from birth (Core facts, d8dee78):
  - `PortfolioHeader.owner` is written once by Op 5 `InitPortfolio` (`Core/SimpleOps.lean:261-268`)
    and no Core op changes it (grep `set_owner`: none). So the owner PDA has to exist at creation.
  - Every owner-gated Core op compares the signer key with `portfolio.owner`:
    Op 7 `VaultOps.lean:71`, Op 11 `TradeAndLiqOps.lean:145-146`, Op 19 `SimpleOps.lean:327`,
    Op 22 `SimpleOps.lean:358`, Op 23 `TradeAndLiqOps.lean:687`.
    A PDA signs only through `invoke_signed` from this program, so Core's own owner check
    becomes "this program authorised it".
  - Deposit (Op 6), refresh (Op 10), liquidation (Op 12/13) and resolved-claim (Op 17) have no owner
    check, so they need no proxy (`VaultOps.lean:36-57`, `TypedAccounts.lean:52-61`).

  Instructions (1-byte opcode); every op but Open needs the NFT holder to sign (N1):
  0 Open       `[crec(W,S), opener(S), percProg, custPda, dex(W), portfolio(W), nftMint(W), openerTok(W), tokProg]`, data `[0, bump]`
               Core Op 5 (PDA-signed) + SPL MintTo 1 + SetAuthority(MintTokens -> None).
  Ops 1-5 share the prefix `[crec, holder(S), holderTok, percProg, custPda]`, then:
  1 Withdraw   `dex, pfl, destTok, mint, vaultPda, tokProg, +markets`   data `[1, amount:u64]`        -> Core Op 7
  2 Trade      `dex, mkt, custPfl, otherPfl, otherOwner(S), +markets`   data `[2, side, <Op 11 data>]` -> Core Op 11
  3 TradeWithMatcher `dex, custPfl, lpPfl, matcherProg, matcherCtx, +mkts/extra` data `[3, <Op 23 data>]` -> Core Op 23
  4 SetMatcher `pfl [, matcherCtx]`   data `[4]`                                                       -> Core Op 22
  5 Close      `pfl, nftMint, tokProg` (rent of pfl + crec to the holder), data `[5]`: Core Op 19 + SPL Burn + close crec.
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

-- Error band 980-999 (specs/README.md).
namespace CErr
  def progMismatch  : UInt64 := 980 -- percProg != crec.percProg (or this program itself)
  def dexMismatch   : UInt64 := 981
  def notHolder     : UInt64 := 982 -- N1: holderTok is not (mint, owner == signer, amount 1, initialized)
  def badMint       : UInt64 := 983 -- NFT mint is not (SPL, decimals 0, supply 0/1, authority = custPda/none, no freeze)
  def badPda        : UInt64 := 984 -- custPda is not PDA["pcus", crec, bump] (or signs at top level)
  def pflMismatch   : UInt64 := 985 -- portfolio != crec.portfolio
  def badTokenAcct  : UInt64 := 986 -- opener token account is not a fresh account of the NFT mint
  def badParams     : UInt64 := 987
  def badSide       : UInt64 := 988
  def birthMismatch : UInt64 := 989 -- read-back after a CPI disagrees with what was requested
  def mintMismatch  : UInt64 := 990 -- nftMint != crec.nftMint
end CErr

/-! ### Exact byte offsets: `CustodyRec` (144 B). All fields 8-aligned. -/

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

/-! ### Pure holder-gate model and its proofs (0 `sorry`, 0 custom axioms)

  The runtime reads four facts from `holderTok` and the signer and requires `holderGate`:
  its mint equals `crec.nftMint`, its token-owner equals the signer key, amount == 1, state == Initialized.
  The mint supply is 1 forever (mint authority removed at Open), so the SPL conservation law
  `Σ amounts of the mint = supply = 1` leaves at most one token account that can pass. -/

def holderGate (mintEq ownerEq : Bool) (amount : UInt64) (state : UInt8) : Bool :=
  mintEq && ownerEq && amount == 1 && state == 1

/-- **THEOREM 1 (`holderGate_iff`)**: the gate is exactly the four conditions of N1. -/
theorem holderGate_iff (m o : Bool) (a : UInt64) (s : UInt8) :
    holderGate m o a s = true ↔ (m = true ∧ o = true ∧ a = 1 ∧ s = 1) := by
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

/-- **THEOREM 2 (`n1_single_holder`)**: if the token accounts of the NFT mint hold at most one token in
    total (the supply is 1 after Open), at most one of them passes the holder gate, whoever the signer is.
    So at any time at most one key can control the position. -/
theorem n1_single_holder (xs : List TokView)
    (hsupply : (xs.map (fun t => t.amount.toNat)).sum ≤ 1) :
    (xs.filter TokView.passes).length ≤ 1 :=
  Nat.le_trans (passes_le_sum xs) hsupply

/-- **THEOREM 3 (`n1_gate_blocks`)**: an amount of 0, or anything other than 1, never passes (the
    RED "amount 0 is refused" row, and a drained account after transfer). -/
theorem n1_gate_blocks (m o : Bool) (a : UInt64) (s : UInt8) (h : a ≠ 1) :
    holderGate m o a s = false := by
  cases hg : holderGate m o a s with
  | false => rfl
  | true => exact absurd ((holderGate_iff m o a s).mp hg).2.2.1 h

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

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

/-- The 32 bytes at `p` (4-aligned, e.g. SPL mint authority at +4) equal the key at `q` (8-aligned);
    8 `u32` loads so no unaligned `u64` access happens. -/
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

/-- N1 plus the bindings every proxied op needs. Accounts are the shared prefix
    `[crec, holder(S), holderTok, percProg, custPda]`.
    - holderTok: classic SPL Token account (165 B), mint == `crec.nftMint`, token owner == `holder`,
      amount == 1, state Initialized (`holderGate`);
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

/-- Append `nTrail ≤ 8` trailing (the loop is bounded to 8 by lean-svm TraceSpillSafe; callers refuse more with badParams) accounts (non-dup, never signers; the writable flag is copied from the
    caller's flag, which the runtime forbids escalating) to CPI `metas`/`infos`
    (pattern: `PercolatorVault.appendTrailReadonlyLoop` PV:1000-1013). -/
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
    Accounts `[mint(W), currentAuthority(S)]`, data `[6, 0, 0]`. After this the supply can never grow (N3). -/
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

/-- Core Op 11 `Trade` `[dex(W), mkt(W), pflL(W), ownerL(S), pflS(W), ownerS(S), +markets]` with the custody portfolio
    on the LONG side (`custLong`) or the SHORT side; `pflA/ownA` fill Core's L slots and `pflB/ownB` its S slots, so the
    caller passes `(custPfl, custPda, otherPfl, otherOwner)` for long and `(otherPfl, otherOwner, custPfl, custPda)`
    for short. Core data = `[11] ++ ix[2..]`. No `if` over account values inside the CPI builder (TraceSpillSafe). -/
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
  memcpy (data + 1) (ixPtr + 2) (ixLen - 2)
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
  memcpy (data + 1) (ixPtr + 1) (ixLen - 1)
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
  SolanaM.require ((← loadU16 m 46) == 0 && (← loadU16 m 48) == 0) CErr.badMint -- no freeze authority

/-- Mint-state check after Open (N3): supply is exactly 1 and the mint authority is gone. -/
def checkFinalNftMint (mint : AccountView) : SolanaM Unit := do
  let m := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 m 0) == 0) CErr.birthMismatch                 -- mint authority None
  SolanaM.require ((← loadU32 m 36) == 1 && (← loadU32 m 40) == 0) CErr.birthMismatch -- supply 1
  SolanaM.require ((← loadU16 m 46) == 0 && (← loadU16 m 48) == 0) CErr.birthMismatch

/-- Op 0 (`Open`): doBind a freshly created Core portfolio to a PDA owner, mint the position NFT to the opener and
    lock the supply at 1. Accounts (9): `0. crec (W,S)` fresh 144 B owned by this program, `1. opener (S)`,
    `2. percProg`, `3. custPda`, `4. dex (W)`, `5. portfolio (W)` fresh Core-owned account,
    `6. nftMint (W)` classic SPL mint (decimals 0, supply 0, authority custPda, no freeze),
    `7. openerTok (W)` fresh token account of the mint owned by `opener`, `8. tokProg`.
    Ix data (2 B): `[0, bump]`. The client creates all fresh accounts and sends Open in the SAME transaction. -/
def handleOpen (input : Ptr) : SolanaM Unit := do
  let (n, crec, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 9 && ix.len >= 2) Err.invalidInstructionData
  let opener     ← AccountView.nextCursor crec
  let percProg   ← AccountView.nextCursor opener
  let custPda    ← AccountView.nextCursor percProg
  let dex        ← AccountView.nextCursor custPda
  let portfolio  ← AccountView.nextCursor dex
  let nftMint    ← AccountView.nextCursor portfolio
  let openerTok  ← AccountView.nextCursor nftMint
  let tokProg    ← AccountView.nextCursor openerTok
  requireNonDup crec; requireNonDup opener; requireNonDup percProg; requireNonDup custPda
  requireNonDup dex; requireNonDup portfolio; requireNonDup nftMint; requireNonDup openerTok
  requireNonDup tokProg
  -- crec: fresh, program-owned, signs its own init (blocks a 2-tx hijack; specs/README.md, RM:663-667)
  SolanaM.require (← AccountView.isSigner crec) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable crec) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr crec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen crec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr crec) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner opener) Err.missingRequiredSignature
  -- Core
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) CErr.progMismatch
  checkCoreDex dex percProg
  -- PDA: exact derivation + must not be a top-level signer (an EOA there would keep control after the sale)
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (!(← AccountView.isSigner custPda)) CErr.badPda
  verifyPda3 TAG_CUST (AccountView.keyPtr crec) bump progId (AccountView.keyPtr custPda) CErr.badPda
  -- NFT mint and the opener's token account
  checkTokenProg tokProg
  checkFreshNftMint nftMint tokProg custPda
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr openerTok) (AccountView.keyPtr tokProg)) CErr.badTokenAcct
  SolanaM.require ((← AccountView.dataLen openerTok) == 165) CErr.badTokenAcct
  let tData := AccountView.dataPtr openerTok
  requireKeyEq tData (AccountView.keyPtr nftMint) CErr.badTokenAcct
  requireKeyEq (tData + 32) (AccountView.keyPtr opener) CErr.badTokenAcct
  SolanaM.require ((← loadU64 tData 64) == 0 && (← loadU8 tData 108) == 1) CErr.badTokenAcct

  -- 1. Core Op 5: custPda becomes the portfolio owner (Core checks the portfolio is fresh, Core-owned, right size).
  cpiInitPortfolio percProg dex portfolio custPda (AccountView.keyPtr crec) bump
  let fData := AccountView.dataPtr portfolio
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) CErr.birthMismatch
  requireKeyEq (fData + PflOff.owner) (AccountView.keyPtr custPda) CErr.birthMismatch
  requireKeyEq (fData + PflOff.dex) (AccountView.keyPtr dex) CErr.birthMismatch
  -- 2. NFT: MintTo 1 then remove the mint authority (N3)
  tokenMintToSigned tokProg nftMint openerTok custPda 1 TAG_CUST (AccountView.keyPtr crec) bump
  cpiRevokeMintAuth tokProg nftMint custPda (AccountView.keyPtr crec) bump
  checkFinalNftMint nftMint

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

/-- Op 1 (`Withdraw`): the holder withdraws collateral to ANY token account `destTok` (the exit path is always open).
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
    Accounts (10 + ≤8 markets): prefix(5), `5. dex (W)`, `6. mkt (W)`, `7. custPfl (W)`, `8. otherPfl (W)`,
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
  SolanaM.require (← AccountView.isSigner otherOwner) Err.missingRequiredSignature
  let rData := AccountView.dataPtr crec
  requireKeyEq (AccountView.keyPtr dex) (rData + RecOff.dex) CErr.dexMismatch
  requireKeyEq (AccountView.keyPtr custPfl) (rData + RecOff.portfolio) CErr.pflMismatch
  let trailStart ← if n > 10 then AccountView.nextCursor otherOwner else pure 0
  if side == 0 then
    cpiTrade percProg dex mkt custPfl custPda otherPfl otherOwner ix.ptr ix.len trailStart (n - 10)
      (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  else
    cpiTrade percProg dex mkt otherPfl otherOwner custPfl custPda ix.ptr ix.len trailStart (n - 10)
      (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  log64 EVT_TRADE side.toUInt64 0 0 0

/-- Op 3 (`TradeWithMatcher`): the custody portfolio is the taker against an LP portfolio's bound matcher.
    Accounts (10 + ≤8): prefix(5), `5. dex (W)`, `6. custPfl (W)`, `7. lpPfl (W)`, `8. matcherProg`, `9. matcherCtx (W)`,
    then the market list and optional extra account exactly as Core Op 23 wants them. Ix data: `[3, <Op 23 data after its opcode>]`. -/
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

/-- Op 4 (`SetMatcher`): doBind (`matcherCtx` passed) or clear (not passed) the custody portfolio's LP matcher.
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
    cpiBindMatcher percProg pfl custPda matcherCtx (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  else
    cpiClearMatcher percProg pfl custPda (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  log64 EVT_SETMATCH (if doBind then 1 else 0) 0 0 0

/-- Op 5 (`Close`): Core closes the (flat, empty) portfolio and refunds its rent to the holder, the NFT is burned and
    `crec` is closed to the holder. Accounts (8): prefix(5) with `holder (S,W)` and `holderTok (W)`, `5. pfl (W)`,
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
  -- N4: Core refuses unless capital = locked = mm = im = 0 and every leg is flat (SimpleOps.lean:322-328).
  cpiClosePortfolio percProg pfl custPda holder (AccountView.keyPtr crec) (← loadU8 rData RecOff.bump)
  tokenBurn tokProg holderTok nftMint holder 1
  -- close crec: lamports to the holder, tombstone (blocks same-tx revival like Core's MAGIC_CLOSED)
  let recLam ← AccountView.lamports crec
  let hLam ← AccountView.lamports holder
  AccountView.setLamports holder (← checkedAdd64 hLam recLam)
  AccountView.setLamports crec 0
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_CLOSED
  log64 EVT_CLOSE 0 0 0 0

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
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.PositionCustody
