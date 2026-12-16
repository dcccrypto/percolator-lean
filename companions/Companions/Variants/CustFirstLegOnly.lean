/-
  Companions.PositionCustody
  Position NFTs over UNMODIFIED Toly Core (`percolator-lean` d8dee78): a Core portfolio is owned
  by a PDA of this program from creation, and whoever holds the position NFT controls it (`holderGate_iff`, `n1_single_holder`).

  Why custody owns the portfolio from birth (Core facts, d8dee78):
  - `PortfolioHeader.owner` is written once by Op 5 `InitPortfolio` (`Core/SimpleOps.lean:261-268`)
    and no Core op changes it (code read: grep `set_owner` finds no writer). So the owner PDA has to exist at creation.
  - The owner-gated Core ops compare the signer key with `portfolio.owner` (code read):
    Op 7 `VaultOps.lean:71`, Op 11 `TradeAndLiqOps.lean:145-146`, Op 19 `SimpleOps.lean:327`,
    Op 22 `SimpleOps.lean:358`, Op 23 `TradeAndLiqOps.lean:687`.
    A PDA's signature comes from `invoke_signed` by this program (Solana runtime), so Core's own owner check
    becomes "this program authorised it".
  - Deposit (Op 6), refresh (Op 10), liquidation (Op 12/13) and resolved-claim (Op 17) have no owner
    check, so they need no proxy (`VaultOps.lean:36-57`, `TypedAccounts.lean:52-61`).

  Instructions (1-byte opcode); every op but 0 and 6 needs the NFT holder to sign (N1):
  0 Open       `[crec(W,S), opener(S), percProg, custPda, dex(W), portfolio(W), nftMint(W), openerTok(W), tokProg, cfg]`, data `[0, bump]`
               percProg/dex must equal the pinned `cfg` (v2; main:O0h, O0i); Core Op 5 (PDA-signed) + SPL MintTo 1 + FreezeAccount(openerTok)
               + SetAuthority(MintTokens -> None).
  Ops 1-5 and 7 share the prefix `[crec, holder(S), holderTok, percProg, custPda]`, then:
  1 Withdraw   `dex, pfl, destTok, mint, vaultPda, tokProg, +markets`   data `[1, amount:u64]`        -> Core Op 7
  2 Trade      `dex, mkt, custPfl, otherPfl, otherOwner(S), +markets`   data `[2, side, <Op 11 data>]` -> Core Op 11
  3 TradeWithMatcher `dex, custPfl, lpPfl, matcherProg, matcherCtx, +mkts/extra` data `[3, <Op 23 data>]` -> Core Op 23
  4 SetMatcher `pfl [, matcherCtx]`   data `[4]`                                                       -> Core Op 22
  5 Close      `pfl, nftMint, tokProg` (rent of pfl + crec + holderTok to the holder), data `[5]`:
               Core Op 19 + SPL Thaw + Burn + CloseAccount(holderTok) + close crec.
  6 InitConfig `[cfg(W), authority(S,W), selfProg, programData, percProg, dex, sysProg]`, data `[6, bump]` (v2): one-shot
               singleton `cfg = PDA["pccf", bump]`; a non-upgrade-authority signer is refused (row main:CF0a), a second
               InitConfig is refused (main:CF2); pins Core + Dex (main:CF1).
  7 Transfer   `pfl(W), nftMint, destTok(W), tokProg, destOwner(S), ixSysvar, +legMarkets`,
               data `[7, snapshot:32, deadlineSlot:u64, maxValueDrop:u64, maxMarkMove:u64, n x (kSide:u64, status:u8, markPrice:u64)]`
               (v2-v6): the custody op that moves the NFT (plain SPL Transfer / Burn / Approve / SetAuthority on the frozen NFT
               account are refused: rows main:X0a-X0d, find2:S1-S3). Clears the Core matcher binding (Op 22), thaws holderTok, moves
               the NFT to destTok, freezes destTok (`transfer_clears_binding`). v3: destOwner (destTok's token owner) must sign
               (find2:D2, D3); transfers to a token account owned by the custody PDA or by a program id are refused (find2:D0, D1). v4:
               the sale commitment is REQUIRED (find3:T2): the portfolio must be byte-for-byte the one the buyer checked (sha256
               of its key and all 976 bytes; find2:G1, G2), the slot must be <= the deadline (find3:E1), and Op 7 must be the last
               top-level instruction of its transaction (find3:W4). v5: Op 7 must also BE that top-level instruction, not a CPI
               from a wrapper (find4:W5, W5b), and the sale commits value as well as state: one `(kSide, status)` per active leg,
               the leg markets as trailing accounts, and a buyer-chosen `maxValueDrop`. v6: the commitment also carries each
               leg's markPrice and a buyer-chosen `maxMarkMove` (find5:K1a, K1b). v7 (same wire format): GIFT MODE (`giftMode`:
               57 B, zero snapshot, both bounds 2^64-1) skips the snapshot and value checks (find6:G1, G1b; the gift-mode
               conjuncts find6:G3a, G3b, G4, G5); an overflowing K-drop cost saturates (see CLAIMS, SATURATION).

  CLAIMS (v7.3, lane lean-custody-fix9, council lean-custody-r9). Each claim line cites suite:row (GREEN in each run listed in
  `ci/custody-evidence.txt`) or a theorem. `ci/custody-claims.tsv` registers each claim line of this file, Verify, the client and the
  spec; `ci/custody-prose.tsv` registers each other prose line; `ci/check-custody-claims.sh` fails CI on a line in neither.
  - EXIT, WITHDRAW. The custody gate on Withdraw is the holder gate (`withdraw_requires_holder`) plus a cap on trailing accounts:
    9 are refused 987 (find8:TR3), 16 are refused 987 (find9:TR4), and 17 fail the account-count check first with the builtin
    InvalidInstructionData (find9:TR5). Custody reads no snapshot and no market status on Withdraw (code read). A holder's
    Withdraw lands after an outsider's 1-unit deposit (find6:E1, find7:AT1d).
  - EXIT, TRADE / TRADE WITH MATCHER. The custody gate is the holder gate (`trade_requires_holder`, `twm_requires_holder`) plus
    the same trailing cap: 9 are refused 987 (find8:TR1, TR2), 16 are refused 987 (find9:TR4), 17 fail the account-count check
    with InvalidInstructionData (find9:TR5). With 9 trailing accounts a plain Core Trade (Op 11) by an owner lands (find8:TR1c),
    and so does a plain Core TradeWithMatcher (Op 23) against Toly's OracleAmm (find9:TR2c), so this cap is custody's. It matters
    where Core needs 9 trailing accounts, for example a TradeWithMatcher on a full 8-leg portfolio whose matcher needs an extra
    account (code read, no row).
  - EXIT, CLOSE. Core Deposit (Op 6) has no owner check and Core CloseAccount (Op 19) needs capital == 0, so an outsider's 1-unit
    Core Deposit landing before the holder's [Withdraw(capital), Close] makes Close fail 119 and the transaction reverts
    (find7:AT1a). Each reverted attempt costs the holder its transaction fee (base fee 5000 lamports per signature, plus its priority fee if set; 3 griefs = 15000
    lamports, find8:ATK8a). Core Withdraw has no withdraw-all amount (2^64-1 -> 108, 0 -> 103; find8:ATK8b), so a griefer who
    front-runs every retry can delay Close, and the refund of the crec + portfolio + NFT-account rent, on every retry, for one fee
    + 1 unit per grief. A retry with the exact capital that is not front-run lands, and the holder receives the griefer's units
    (find7:AT1b, find8:ATK8a). A plain Core portfolio behaves the same (find7:AT1c).
  - GIFT. A gift or a move to one's own other key, signed by the holder and the receiver, landed after an outsider's deposit
    (find6:G1) and after an outsider's refresh of a leg (find6:G1b). Gift mode reads no portfolio byte and no market. The deadline
    (994, find6:G6) and last-top-level (995, find6:G7) checks still apply.
  - PRICED SALE. Not guaranteed to land (disclosed liveness cost): a write to the portfolio between the snapshot and the landing
    fails it (993; find2:G1, find6:G2), as do a K-drop cost above `maxValueDrop` and a mark further than `maxMarkMove` from the
    committed one (997; find6:Ku1, Kd1, find8:RS1-RS5) and a market status change (997; find4:M5, find8:RS5). Core Refresh (Op 10)
    and Deposit (Op 6) are permissionless, so a griefer who watches the mempool can fail each attempt for one transaction fee.
    A failed sale reverts as one transaction: the NFT stays with the seller (find2:G1b), and the attempt costs its fee payer the fee.
    Committing value instead of bytes for the fields those ops touch was rejected: it re-opens the field-list bypasses v4 closed
    (council lean-custody-r3 veto class).
  - SALE VALUE CHECK. Kernel-checked for ONE leg: `checkLegValue_checks`, `checkMarkBound_ok`, `checkMarkBound_refuses`,
    `markWithin_iff`. No theorem covers the loop over the legs or the summed K-drop cost (council lean-custody-r7 #3, r8 #1). Rows:
    on a 2-leg position, each leg's K-drop cost under `maxValueDrop` with their sum over it (find8:RS1), maxValueDrop = sum - 1
    (find8:RS2), a K-drop, a mark move up or down, or a status flip on the second leg only (find8:RS3, RS4, RS4d, RS5), a K rise on
    one leg not offsetting a drop on the other (find8:RS7), controls that land (find8:RS6, RS6d); on an 8-leg position (slots 0-7),
    slot 7 alone with a K-drop over maxValueDrop, a mark +1001 or a status flip (find9:LG1, LG2, LG3), slot 1 mark -1001 (find9:LG4),
    maxValueDrop = the 8-leg sum - 1 (find9:LG5), 7 commitments for 8 legs (987, find9:LG6), a control that lands (find9:LG7); with
    slot 1 freed between two legs, the leg after the gap (find9:GP1, GP2; control GP3). One-leg rows: find6:Ku1, Ku2, Kd1, Kd2.
  - SATURATION. A leg cost or a running K-drop sum past 2^64-1 counts as 2^64-1 (the `mulHi64` guard, `satAdd64`). With
    maxValueDrop = 2^64-2 such a sale is refused 997 although the sum mod 2^64 is below 2^64-2 (find9:W1 two legs, W3 one leg);
    with maxValueDrop = 2^64-1 it lands (find9:W2, find6:O2, O4), and with maxValueDrop = 0 it is refused 997 (find6:O1, O3).
    A wrapping add instead of `satAdd64` lands W1 (mutant CustWrapAdd). `tests/CustodyArithSim.lean` compares both with exact
    Nat math (CI).
  - PENDING CLAIMS. A leg's PnL claim that is not in capital is not bound by the commitment. A claim that Core would pay at the
    snapshot can be left pending by the buyer's first refresh while the sale still lands. Rows for the causes we know: another
    winner's refresh with a fresh lazy gain (find8:PT3), a K rise on the bought leg (find8:PT1b; control PT1a), and on a
    fronting-on market the insurance authority's WithdrawInsurance (find8:PT2b; control PT2a; disclosed residual R-4). Other causes
    are not ruled out. `verifyPosition` flags such a claim as "not in capital yet" (unit6:C11, find6:R1). The remedy is that the
    seller refreshes the leg before the snapshot, so the payout is in capital, which the commitment binds (find6:R1).
  A programmatic escrow cannot CPI Op 7 (v5; find4:W5, W5b): sales are one co-signed transaction (payment + Op 7 last).

  v2 (council lean-custody-r1): the NFT token account is FROZEN at Open and after each Op 7 (freeze authority = custPda; rows
  main:O1b, X0h), so a plain SPL Transfer / Burn / Approve / SetAuthority on it is refused by the SPL Token program (main:X0a-X0d,
  find2:S1-S3). Op 7 clears the Core matcher binding (`transfer_clears_binding`; main:X0i, find:F1b). Core's portfolio `owner` is
  the PDA and Core has no op that changes it (SO:261-269, :353-366; code read). After a sale the old holder's Withdraw, Trade,
  rebind and Op 23 drain are refused (main:X1a, X1b, X1c, X0j; find:F1c, F1e, F1f).
-/
import LeanSVM
import Percolator.Layout

namespace Companions.Variants.CustFirstLegOnly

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
  def notHolder     : UInt64 := 982 -- N1: holderTok is not (mint, owner == signer, amount 1, initialized)
  def badMint       : UInt64 := 983 -- NFT mint is not (SPL, decimals 0, supply 0/1, authority = custPda/none, no freeze) (main:O0a-O0d)
  def badPda        : UInt64 := 984 -- custPda is not PDA["pcus", crec, bump] (or signs at top level)
  def pflMismatch   : UInt64 := 985 -- portfolio != crec.portfolio
  def badTokenAcct  : UInt64 := 986 -- opener token account is not a fresh account of the NFT mint
  def badParams     : UInt64 := 987
  def badSide       : UInt64 := 988
  def birthMismatch : UInt64 := 989 -- read-back after a CPI disagrees with what was requested
  def mintMismatch  : UInt64 := 990 -- nftMint != crec.nftMint
  def badCfg        : UInt64 := 991 -- cfg is not the initialised custody config (v2)
  def notUpgradeAuth : UInt64 := 992 -- InitConfig signer is not this program's upgrade authority (v2)
  def snapshotMismatch : UInt64 := 993 -- Op 7: sha256(pfl key ‖ all 976 portfolio bytes) != the buyer's committed snapshot (v4)
  def saleExpired   : UInt64 := 994 -- Op 7: Clock.slot > the committed deadline slot (v4)
  def notLastIx     : UInt64 := 995 -- Op 7: not the last top-level instruction of its transaction / not the Instructions sysvar (v4) /
                                    --       (v5) not invoked directly at the top level (a wrapper program CPIs it)
  def legMarketMismatch : UInt64 := 996 -- Op 7 (v5): a leg-market account is not the leg's Core market (key, owner, size, magic)
  def valueDrift    : UInt64 := 997 -- Op 7 (v5): a leg market's status changed, or the K-moves since the commitment cost the
                                    --       position more than the committed `maxValueDrop` (v7: incl. a cost beyond u64, saturated; find8:RS1, find9:W1);
                                    --       (v6) a leg's mark moved more than `maxMarkMove` either way (find6:Ku1, Kd1)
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
  its mint equals `crec.nftMint`, its token-owner equals the signer key, amount == 1, state == Frozen (v2: custody freezes
  the NFT account at Open and after each Op 7, rows main:O1, X0; SPL refuses plain moves of a frozen account, main:X0, find2:S1-S3).
  The mint supply stays 1 after Open: the mint authority is removed (main:O1, O2), so the SPL conservation law
  `Σ amounts of the mint = supply = 1` leaves at most one token account that can pass. -/

def holderGate (mintEq ownerEq : Bool) (amount : UInt64) (state : UInt8) : Bool :=
  mintEq && ownerEq && amount == 1 && state == 2

/-- **THEOREM 1 (`holderGate_iff`)**: the gate is exactly the four conditions of N1. -/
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

/-- **THEOREM 2 (`n1_single_holder`)**: if the token accounts of the NFT mint hold at most one token in
    total (the supply is 1 after Open), at most one of them passes the holder gate, whoever the signer is.
    So, while the supply is 1 (main:O2a-O2c), at most one key passes the gate. -/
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

/-- Append `nTrail ≤ 8` trailing (the loop runs at most 8 times for lean-svm TraceSpillSafe; callers refuse more with badParams, rows find8:TR1-TR3, find9:TR4; code read) accounts (non-dup, signer flag 0; the writable flag is copied from the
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
    Accounts `[mint(W), currentAuthority(S)]`, data `[6, 0, 0]`. After this a MintTo and a reset of the mint authority are refused by SPL (N3; main:O2). -/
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
@[noinline] def keyAtEq (p q : Ptr) : SolanaM Bool := do
  let buf ← stackAlloc 32
  memcpy buf p 32
  pubkeyEq buf q

/-- The four LE words at `k` are `BPFLoaderUpgradeab1e11111111111111111111111`. -/
def keyIsUpgradeableLoader (k : Ptr) : SolanaM Bool := do
  return (← loadU64 k 0) == LOADER_UP_W0 && (← loadU64 k 8) == LOADER_UP_W1 &&
         (← loadU64 k 16) == LOADER_UP_W2 && (← loadU64 k 24) == LOADER_UP_W3

/-- The canonical config address (v3, council lean-custody-r2 finding 3): `cfg` is the PDA of seeds `["pccf"]` with the
    CANONICAL bump (the first valid bump from 255 down, the `sol_try_find_program_address` search), so one address per custody
    program passes; another bump or a lookalike account is refused 991 (find2:C0, C1). Returns that bump. -/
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

/-- The initialised custody config (v2): owned by this program, 80 B, magic "PCCF", and (v3) at the canonical PDA
    address. `InitConfig` writes that magic; InitConfig by a non-upgrade-authority is refused 992 (main:CF0); lookalike configs are refused
    991 (find2:C1-C4, C6-C8). -/
def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) CErr.badCfg
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) CErr.badCfg
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_CCFG) CErr.badCfg
  let _ ← requireCanonicalCfg cfg progId

/-- A classic SPL token account of `nftMint` that may RECEIVE the NFT (Open's openerTok, Transfer's destTok):
    165 B, mint == nftMint, amount 0, state Initialized (not frozen), no delegate, no close authority (find2:D4, D5,
    D6). The caller checks the token owner where it needs it. -/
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
  -- v2: the freeze authority must be Some(custPda) (main:O0b, O0c)
  SolanaM.require ((← loadU16 m 46) == 1 && (← loadU16 m 48) == 0) CErr.badMint
  SolanaM.require (← keyAtEq (m + 50) (AccountView.keyPtr custPda)) CErr.badMint

/-- Mint-state check after Open (N3): supply is exactly 1, the mint authority is gone, the freeze authority is
    still custPda, and the opener's NFT account is frozen. -/
def checkFinalNftMint (mint openerTok custPda : AccountView) : SolanaM Unit := do
  let m := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 m 0) == 0) CErr.birthMismatch                 -- mint authority None
  SolanaM.require ((← loadU32 m 36) == 1 && (← loadU32 m 40) == 0) CErr.birthMismatch -- supply 1
  SolanaM.require ((← loadU16 m 46) == 1 && (← loadU16 m 48) == 0) CErr.birthMismatch
  SolanaM.require (← keyAtEq (m + 50) (AccountView.keyPtr custPda)) CErr.birthMismatch
  let t := AccountView.dataPtr openerTok
  SolanaM.require ((← loadU64 t 64) == 1 && (← loadU8 t 108) == TOK_FROZEN) CErr.birthMismatch

/-- Op 0 (`Open`): doBind a freshly created Core portfolio to a PDA owner, mint the position NFT to the opener and
    lock the supply at 1. Accounts (9): `0. crec (W,S)` fresh 144 B owned by this program, `1. opener (S)`,
    `2. percProg`, `3. custPda`, `4. dex (W)`, `5. portfolio (W)` fresh Core-owned account,
    `6. nftMint (W)` classic SPL mint (decimals 0, supply 0, authority custPda, no freeze),
    `7. openerTok (W)` fresh token account of the mint owned by `opener`, `8. tokProg`, `9. cfg` (v2: the pinned
    Core program id and Dex). Ix data (2 B): `[0, bump]`. The fresh accounts may be created in an earlier transaction:
    `crec` must sign Open (code read), and a front-run of the portfolio makes Open fail (row main:O0j). -/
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
  -- crec: fresh, program-owned, signs its own init (blocks a 2-tx hijack; specs/README.md, RM:663-667)
  SolanaM.require (← AccountView.isSigner crec) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable crec) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr crec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen crec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr crec) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner opener) Err.missingRequiredSignature
  -- Core: v2 pins percProg and dex to the singleton cfg (Toly's certified Core on this cluster, our canonical Dex),
  -- so no NFT of this program can front a fake Core or a foreign Dex (council lean-custody-r1 finding 2).
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) CErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) CErr.dexMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) CErr.progMismatch
  checkCoreDex dex percProg
  -- PDA: exact derivation + must not be a top-level signer (an EOA there would keep control of the portfolio; main:O0f, O0g)
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (!(← AccountView.isSigner custPda)) CErr.badPda
  verifyPda3 TAG_CUST (AccountView.keyPtr crec) bump progId (AccountView.keyPtr custPda) CErr.badPda
  -- NFT mint and the opener's token account
  checkTokenProg tokProg
  checkFreshNftMint nftMint tokProg custPda
  checkFreshNftTokAcct openerTok nftMint tokProg
  requireKeyEq (AccountView.dataPtr openerTok + 32) (AccountView.keyPtr opener) CErr.badTokenAcct

  -- 1. Core Op 5: custPda becomes the portfolio owner (Core checks the portfolio is fresh, Core-owned, right size).
  cpiInitPortfolio percProg dex portfolio custPda (AccountView.keyPtr crec) bump
  let fData := AccountView.dataPtr portfolio
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) CErr.birthMismatch
  requireKeyEq (fData + PflOff.owner) (AccountView.keyPtr custPda) CErr.birthMismatch
  requireKeyEq (fData + PflOff.dex) (AccountView.keyPtr dex) CErr.birthMismatch
  -- 2. NFT: MintTo 1, freeze the opener's account (v2: frozen, so SPL refuses plain moves, main:X0), remove the mint authority (N3)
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

/-- Op 1 (`Withdraw`): the holder withdraws collateral to a token account `destTok` of their choice. Custody's gate is the
    holder gate and the 8-trailing-account cap (find8:TR3); a Withdraw landed after an outsider's deposit (find6:E1, find7:AT1d).
    Close can be delayed: see CLAIMS in the module header.
    Accounts (11 + ≤8 markets; find8:TR3, find9:TR4, TR5): prefix(5), `5. dex (W)`, `6. pfl (W)`, `7. destTok (W)`, `8. mint`, `9. vaultPda (W)`,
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
    Accounts (10 + ≤8 markets; find8:TR1, find9:TR4, TR5): prefix(5), `5. dex (W)`, `6. mkt (W)`, `7. custPfl (W)`, `8. otherPfl (W)`,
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
    Accounts (10 + ≤8; find8:TR2, find9:TR4, TR5): prefix(5), `5. dex (W)`, `6. custPfl (W)`, `7. lpPfl (W)`, `8. matcherProg`, `9. matcherCtx (W)`,
    then the market list and optional extra account in Core Op 23's order (9 and 16 trailing accounts are refused 987, find8:TR2, find9:TR4; 17 fail the count check, find9:TR5). Ix data: `[3, <Op 23 data after its opcode>]`. -/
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
  -- N4: Core CloseAccount checks the portfolio is empty (SimpleOps.lean:322-328); refused with an open leg (main:K0) or capital (find7:AT1a).
  let bump ← loadU8 rData RecOff.bump
  cpiClosePortfolio percProg pfl custPda holder (AccountView.keyPtr crec) bump
  -- v2: the NFT account is frozen; thaw it, burn the NFT, close the empty account (its rent to the holder)
  cpiFreezeThaw tokProg holderTok nftMint custPda 11 (AccountView.keyPtr crec) bump
  tokenBurn tokProg holderTok nftMint holder 1
  cpiCloseTokAcct tokProg holderTok holder holder
  -- close crec: lamports to the holder, tombstone (blocks same-tx revival like Core's MAGIC_CLOSED)
  let recLam ← AccountView.lamports crec
  let hLam ← AccountView.lamports holder
  AccountView.setLamports holder (← checkedAdd64 hLam recLam)
  AccountView.setLamports crec 0
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_CLOSED
  log64 EVT_CLOSE 0 0 0 0

/-- Op 6 (`InitConfig`, v2): create the singleton config `cfg = PDA["pccf", bump]` pinning the Core program id and the
    canonical Dex. A signer that is not the custody program's upgrade authority (read from its ProgramData account) is
    refused 992 (main:CF0a, CF0b), so a front-run of the pin after a deploy is refused. One-shot: the PDA must still be a system-owned
    empty account (main:CF2).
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
  -- v3: one cfg per program: the key must be the canonical PDA and the ix bump the canonical bump (find2:C0, C1)
  SolanaM.require ((← requireCanonicalCfg cfg progId) == bump) CErr.badCfg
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
    `sha256(pfl.key ‖ pfl.data[0..976])` equals them. The hash input is the whole 976 B Core portfolio account (header: capital,
    totalLockedMm, totalMm, totalIm, matcherCtx, ...; all 8 leg slots: active, side, market, rawBasis, entryK, posPnl, cached
    margins, lastRefreshSlot, lockedMm). The buyer received the committed bytes, matcherCtx aside (find3:E3). A change between
    the buyer's check and the landing failed the sale 993 in rows: withdraw (find2:G1), leg opened / grown (find2:G5a, G5b),
    close + withdraw and partial reduce (find3:V1, V2), refresh (find3:E4), outsider deposit (find6:G2). There is no field list
    to route around. -/
@[noinline] def checkSaleSnapshot (pfl : AccountView) (snapPtr : Ptr) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen pfl) == PflOff.size) CErr.pflMismatch
  let buf ← stackAlloc 72
  let vec := buf + 40
  storeU64 vec 0  (AccountView.keyPtr pfl);  storeU64 vec 8  32
  storeU64 vec 16 (AccountView.dataPtr pfl); storeU64 vec 24 PflOff.size
  let rc ← sysSha256 vec 2 buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← keyAtEq snapPtr buf) CErr.snapshotMismatch

/-- v4 (council lean-custody-r3 finding 2): Op 7 is the LAST top-level instruction of its transaction. The buyer (destOwner)
    co-signs the whole transaction, and once Op 7 has run the buyer is the holder; a later instruction of the same transaction
    could otherwise use the buyer's signature as a holder signature (e.g. a custody Withdraw to the seller's account).
    `ixSysvar` must be the Instructions sysvar (`Sysvar1nstructions1…`, contents written by the runtime): its first u16 is the
    number of top-level instructions and its last u16 the index of the one running now. Uses byte loads (any alignment; code read). -/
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

/-- Little-endian u16 at `d + k` (byte loads: any alignment; code read). -/
def loadU16b (d : Ptr) (k : UInt64) : SolanaM UInt64 := do
  return (← loadU8 d k).toUInt64 + (← loadU8 d (k + 1)).toUInt64 * 256

/-- v5 (council lean-custody-r4 finding 1): Op 7 runs DIRECTLY at the top level, not inside a CPI from another program.
    `requireLastInstruction` by itself checks the top-level index, so a seller's wrapper program sent as the last top-level
    instruction could CPI Op 7 and then, in the same wrapper call, CPI a custody Withdraw with the buyer's (now holder's)
    signature. Here the current top-level instruction, read from the Instructions sysvar (already checked to be the real sysvar
    and the last instruction), must have THIS program as its program id and the same data bytes as this instruction
    (sha256 of both compared). A wrapper that CPIs Op 7 is refused 995 (find4:W5, W5b); an instruction appended after Op 7 is
    refused 995 (find3:W4). Custody's Op 7 CPIs Core Op 22 and SPL Token (code read).
    Sysvar layout (Agave `construct_instructions_data`): u16 count, u16 offsets[count], per instruction u16 nAccounts,
    nAccounts x (u8 flags, 32 B key), 32 B program id, u16 data length, data; then u16 current index.
    Assumption (council lean-custody-r5 note): the u16 offsets are exact. That holds (Agave code read) for its instructions sysvar (>= 4.0
    rejects offsets above u16; a 1232 B transaction yields a sysvar far below 64 KB, so the older `as u16` truncation of
    `construct_instructions_data` is not reached; Agave code read, no row). -/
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

/-- v7 (council lean-custody-r6 #6): the mark bound as a pure predicate: `|markNow - markC| <= bound`, in EITHER direction
    (`markWithin_iff` in PositionCustodyVerify states it over `Nat`). -/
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

/-- v7: high 64 bits of the 128-bit product `a * b` (the limb split of LeanSVM `mulDiv128Slow`). `mulDiv64Ceil a b d` does not
    overflow when `mulHi64 a b < d - 1` (then `a * b < (d - 1) * 2^64`, so the ceiling quotient is < 2^64 - 1). `mulHi64` and the
    leg cost are compared with exact Nat math over an extremes grid + 200,000 random pairs in `tests/CustodyArithSim.lean` (run by
    `ci/check-custody-elf.sh`). -/
def mulHi64 (a b : UInt64) : UInt64 :=
  let m : UInt64 := 0xFFFFFFFF
  let p0 := (a &&& m) * (b &&& m)
  let p1 := (a &&& m) * (b >>> 32)
  let p2 := (a >>> 32) * (b &&& m)
  let p3 := (a >>> 32) * (b >>> 32)
  let mid := (p0 >>> 32) + (p1 &&& m) + (p2 &&& m)
  p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

/-- v5: one active leg's value check. `mkt` must be the leg's own Core market (key == `leg.market`, owned by `percProg`, 464 B,
    magic) (996); its status must equal the committed status byte, and if the leg-side K index fell below the committed one,
    the cost to the position `ceil(rawBasis * (kCommitted - kNow) / (POS_SCALE * K_SCALE))` (Core's own settle-loss formula,
    `Kernels.settleAndRefreshLeg`) is added to the running total at `acc + 8`. `acc + 0` counts the commitments used. v6: the
    market's markPrice must also be within `maxMarkMove` (`acc + 16`) of the leg's committed mark (997), whichever way it moved
    (`checkMarkBound`). v7 (council lean-custody-r6 #5): a leg loss that does not fit in a u64 counts as `U64_MAX` and the running
    total saturates at `U64_MAX` (`satAdd64`): an overflowing leg cost or K-drop sum was refused 997, not with an arithmetic error,
    at maxValueDrop 0 (find6:O1, O3), and landed with `maxValueDrop = U64_MAX` (find6:O2, O4). -/
@[noinline] def checkLegValue (lp : Ptr) (percProg mkt : AccountView) (cbase acc : Ptr) (nLegs : UInt64) : SolanaM Unit := do
  let j ← loadU64 acc 0
  SolanaM.require (j < nLegs) CErr.badParams
  if j > 0 then
    storeU64 acc 0 (j + 1) -- (mutant: legs after the first are counted, not checked)
    return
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
    let l ← if mulHi64 rb (kc - kNow) < POS_SCALE * K_SCALE - 1 then mulDiv64Ceil rb (kc - kNow) (POS_SCALE * K_SCALE) else pure U64_MAX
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

/-- v5 (council lean-custody-r4 finding 2): the sale commits VALUE as well as state. The byte-exact snapshot fixes each portfolio
    byte, but a leg's worth also depends on its market: Core moves the side index K eagerly with each mark-price step and each
    funding payment, netted together in one `applySidePay` (`handleUpdateOracle`, SimpleOps:199-257; a step whose funding
    offsets the price move leaves K unchanged, see `checkSaleValue`), and a leg's unrealised PnL is
    `rawBasis * (K - entryK) / (POS_SCALE * K_SCALE)`. A seller who is a leg market's oracle authority could otherwise move the
    price between the buyer's check and the landing. Op 7 carries one `(kSide, status)` commitment per active leg (slot order) and
    the accounts after the Instructions sysvar are those legs' markets. Refuse unless: the number of commitments equals the
    number of active legs (987; find4:M4), each market account is the leg's Core market (996; find4:M3), its status is unchanged
    (997; find4:M5, find8:RS5), its markPrice is within `maxMarkMove` (the u64 at data offset 49) of the committed mark (997, v6;
    find6:Ku1, Kd1, find8:RS4, RS4d), and the summed cost of K-drops since the commitment is <= `maxValueDrop` (the u64 at data
    offset 41) (997; find8:RS1-RS3). A K-rise (a gain to the buyer) counts as 0 (find6:L1) and does not offset a drop on another
    leg (find8:RS7). Why both K and the mark: Core's Op 4 nets the price step against funding in ONE `applySidePay` (SimpleOps:236-252), so
    a step whose funding offsets the price move leaves K unchanged while markPrice and lastOracleSlot move; K alone
    would not see it. The committed mark closes that channel (a K-neutral step moves the mark by the step, which `maxMarkMove`
    bounds). `lastOracleSlot` is NOT committed: it gates staleness, not PnL (code read), and committing it would fail a sale that a
    no-op oracle ping touched. Not bounded, disclosed: margin health beyond the mark (cachedMm/Im), the ADL side scale
    (a bankrupt liquidation can shrink a leg's effective size without moving K: value per raw unit is unchanged), the
    realised-pool / insurance BACKING of posPnl (the market's insurance authority can withdraw unencumbered insurance), and K-rises.
    Kernel-checked for ONE leg (`checkLegValue_checks`, `checkMarkBound_ok`, `markWithin_iff`). No theorem covers the loop over
    the legs or the summed cost (council lean-custody-r7 #3, r8 #1). Rows on a 2-leg position: each leg under maxValueDrop with
    the sum over it (find8:RS1), sum - 1 (RS2), a K-drop / mark up / mark down / status flip on the second leg only (RS3, RS4,
    RS4d, RS5), controls that land (RS6, RS6d). One-leg boundaries: find6:Ku1, Ku2, Kd1, Kd2; saturation: find6:O1-O4. -/
@[noinline] def checkSaleValue (pfl percProg firstMkt : AccountView) (ix : LeanSVM.ByteSlice) (nLegs : UInt64) : SolanaM Unit := do
  let acc ← stackAlloc 24
  storeU64 acc 0 0; storeU64 acc 8 0; storeU64 acc 16 (← loadU64 ix.ptr 49)
  saleValueLoop (AccountView.dataPtr pfl + PflOff.headerSize) percProg firstMkt (ix.ptr + XFER_BASE_LEN) acc 0 nLegs
  SolanaM.require ((← loadU64 acc 0) == nLegs) CErr.badParams
  SolanaM.require ((← loadU64 acc 8) <= (← loadU64 ix.ptr 41)) CErr.valueDrift

/-- v7 (council lean-custody-r6 #4): GIFT MODE. Op 7 data of exactly 57 bytes (no leg commitments) whose snapshot is 32 zero
    bytes and whose `maxValueDrop` and `maxMarkMove` are both `U64_MAX`: the receiver (destOwner, who signs) accepts the position
    in whatever state it is. Used for a gift or a move to one's own other key. A priced sale commits a real sha256, which is all-zero with
    probability 2^-256; a zero snapshot without both bounds at U64_MAX, or with leg commitments, is not a gift (find6:G3a, G3b,
    G5), nor is a real snapshot with both bounds at U64_MAX (find6:G4). -/
def giftMode (len s0 s1 s2 s3 maxDrop maxMark : UInt64) : Bool :=
  len == XFER_BASE_LEN && s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && maxDrop == U64_MAX && maxMark == U64_MAX

/-- v7: read the gift-mode fields of the Op 7 data (byte loads at fixed offsets < 57; `xferLenOk` already holds). -/
@[noinline] def isGift (ix : LeanSVM.ByteSlice) : SolanaM Bool := do
  return giftMode ix.len (← loadU64 ix.ptr 1) (← loadU64 ix.ptr 9) (← loadU64 ix.ptr 17) (← loadU64 ix.ptr 25)
    (← loadU64 ix.ptr 41) (← loadU64 ix.ptr 49)

/-- v4-v7: the sale commitment. A gift (`giftMode`) checks nothing more: it reads no portfolio byte and no market. A gift
    landed after an outsider's deposit (find6:G1) and after an outsider's refresh of a leg (find6:G1b) between signing and
    landing (council lean-custody-r6 #4). Anything else is a priced sale: the byte-exact snapshot (993,
    `checkSaleSnapshot`) and the per-leg value commitment (987 / 996 / 997, `checkSaleValue`) over the markets that follow the
    Instructions sysvar. -/
def checkSaleCommit (pfl percProg ixSysvar : AccountView) (ix : LeanSVM.ByteSlice) (nLegs : UInt64) : SolanaM Unit := do
  if (← isGift ix) then return
  checkSaleSnapshot pfl (ix.ptr + 1)
  -- v5: the leg markets follow the Instructions sysvar (none when the portfolio has no active leg)
  let firstMkt ← if nLegs > 0 then AccountView.nextCursor ixSysvar else pure ixSysvar
  checkSaleValue pfl percProg firstMkt ix nLegs

/-- v4: the sale deadline. `Clock.slot <= deadlineSlot` (the u64 at data offset 33), else 994: a co-signed sale (or gift) landed after its
    deadline, e.g. held on a durable nonce, is refused (find3:E1, find6:G6). -/
def requireBeforeDeadline (ix : LeanSVM.ByteSlice) : SolanaM Unit := do
  SolanaM.require ((← getSlot) <= (← loadU64 ix.ptr 33)) CErr.saleExpired

/-- v4 (council lean-custody-r3 finding 4): read-back after the Op 22 clear CPI: the portfolio's 32-byte `matcherCtx` is zero. -/
def requireMatcherCleared (pfl : AccountView) : SolanaM Unit := do
  let d := AccountView.dataPtr pfl
  SolanaM.require ((← loadU64 d PflOff.matcherCtx) == 0 && (← loadU64 d (PflOff.matcherCtx + 8)) == 0 &&
                   (← loadU64 d (PflOff.matcherCtx + 16)) == 0 && (← loadU64 d (PflOff.matcherCtx + 24)) == 0) CErr.birthMismatch

/-- Op 7 (`Transfer`, v2): the custody op that moves the position NFT (SPL refuses plain moves of the frozen NFT account: main:X0,
    find2:S1-S3). Atomically: (1) clear the custody portfolio's
    Core matcher binding (Op 22 without a ctx), so no binding made by the old holder survives the sale (council
    lean-custody-r1 finding 1); (2) thaw `holderTok`; (3) move the NFT to `destTok` (holder signs); (4) freeze
    `destTok`. `destTok` is a fresh NFT-mint token account owned by `destOwner`, who signs (find2:D2, D3); a `destTok` owned by
    the custody PDA or by a program id is refused (find2:D0, D1).
    Accounts (11 + n, v5): prefix(5) with `holderTok (W)`, `5. pfl (W)`, `6. nftMint`, `7. destTok (W)`, `8. tokProg`,
    `9. destOwner (S)` (v3: the destination token account's owner, who must sign), `10. ixSysvar` (v4: the Instructions sysvar),
    `11..` (v5) the Core market of each active leg, in leg-slot order.
    Ix data (v6, required): `[7, snapshot:[u8;32], deadlineSlot:u64, maxValueDrop:u64, maxMarkMove:u64]` + one
    `(kSide:u64, status:u8, markPrice:u64)` per active leg (57 + 17n B, n <= 8); any other length 987 (the v5 49 + 9n form too). Before anything moves: Op 7 is the last top-level instruction and is
    itself that top-level instruction, not a CPI (995), `Clock.slot <= deadlineSlot` (994), the portfolio is byte-exactly the
    committed snapshot (993, `checkSaleSnapshot`), and each leg market is the leg's own (996) with unchanged status, summed K-drops
    within `maxValueDrop` and marks within `maxMarkMove` of the committed ones (997, `checkSaleValue`; rows: see CLAIMS,
    SALE VALUE CHECK). A buyer should co-sign a sale whose snapshot is the hash of the bytes they checked and whose K/status/mark
    are the ones they priced. v7: a gift or a
    move to one's own other key uses GIFT MODE (`checkSaleCommit`: zero snapshot, both bounds 2^64-1, 57 B), which checks no
    portfolio byte and no market (the receiver accepts the position as it is); 995 and 994 still apply. -/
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
  -- v3 (council lean-custody-r2 finding 2): the new holder must be able to sign: destOwner signs this transaction and is
  -- the destination account's token owner (find2:D2, D3); a destination owned by the custody PDA or a program id is refused
  -- (find2:D0, D1).
  SolanaM.require (← AccountView.isSigner destOwner) Err.missingRequiredSignature
  requireKeyEq (AccountView.dataPtr destTok + 32) (AccountView.keyPtr destOwner) CErr.badTokenAcct
  -- v4 (council lean-custody-r3): the required sale commitment, checked on the portfolio as it is NOW (after any earlier
  -- instruction of the same transaction), before anything moves.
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

end Companions.Variants.CustFirstLegOnly
