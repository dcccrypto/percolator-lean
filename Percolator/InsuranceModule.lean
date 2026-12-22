/-
  Percolator.InsuranceModule
  Formally verified, standalone, zero-admin-key Insurance LP Share-Pool Program
  for `percolator-lean` (`insurance_module.so`).

  Design:
  1. `CreateMarket` in Core `Percolator.Program` immutably pins `Mkt.insuranceAuth = poolPda`,
     where `poolPda = PDA(["ins_pool", mkt.key, cooldownSlots_le], insModuleProg)`.
  2. `InitPool` (Op 0): One-shot immutable setup verifying `pool` is the exact off-curve PDA
     `SHA-256("ins_pool" || mkt.key || cooldownSlots_le || bump || selfProg || "ProgramDerivedAddress")`,
     owned by this program, fresh (`magic == 0`), and bound to genuine Core `(dex, mkt, quoteMint)`
     with `mkt.insuranceAuth == pool.key`.
  3. `Deposit` (Op 1): Permissionless LP deposit with zero `insFronted` dilution (Issue `#252`):
     - For insurance pools (`kind = 0`), requires `mkt.insFronted == 0` (`PErr.nonzeroState`) BEFORE
       CPI and reads live liquid NAV `I` (`mkt.insurance`, or `mkt.buffer` for `kind = 1`).
     - First deposit locks `DEAD_INS_SHARES = 1_000` (plus any pre-existing donated `nav`),
       defeating ERC-4626 donation inflation AND guaranteeing `pool.totalShares >= 1_000 > 0` forever.
     - Subsequent deposits mint `floor(amount * totalShares / nav)` (zero dilution!).
     - CPIs into Core `Op 8 DepositInsurance(amount)` forwarding `owner` as signer.
  4. `Withdraw` (Op 2): Permissionless LP exit at ANY time — EVEN when `mkt.insFronted > 0`!
     - Enforces optional `cooldownSlots` (`curSlot >= (lastDepositBucket << 4) + cooldownSlots`).
     - Cash-only pro-rata payout: `payout = floor(burnShares * I / totalShares) <= I`!
     - Because `DEAD_INS_SHARES = 1_000` stays locked in `totalShares`, EVERY LP can burn 100%
       of their receipt shares even while `insFronted > 0` (zero lock-in!), while staying LPs
       preserve a monotonically non-decreasing cash-per-share floor and retain 100% claim on
       senior repayments of `F`.
     - If `payout > 0`, PDA-signed CPI (`invoke_signed`) into Core `Op 9 WithdrawInsurance(payout)`.
  5. `CloseReceipt` (Op 3): Reclaims 100% rent lamports of an empty (`shares == 0`) `InsReceipt`,
     zeroing all bytes and permanently stamping `MAGIC_CLOSED` ("DEAD") to prevent same-tx revival.
  6. Optional `minShares` deposit slippage guard (17-byte `Deposit`; `IErr.minSharesNotMet`), checked
     before any state write or CPI.
  7. Optional bank-run-resistant queued exits: `InitPool` may bind `withdrawDelaySlots > 0` into a
     5-seed PDA `["ins_pool", mkt.key, cooldownSlots_le, withdrawDelaySlots_le, bump]` (a zero delay keeps
     the legacy 4-seed address). `RequestWithdraw` (Op 4) queues shares without burning them (the LP
     stays exposed to losses), `CancelWithdraw` (Op 5) clears the queue, and `Withdraw` then needs
     `0 < burn <= pending` and `curSlot >= unlockSlot`.
  8. Reincarnation guard (Issue #54 #5, `F3`): `InitPool` binds `pool.marketId := mkt.marketId`. `Deposit`
     rejects a live Core market whose `marketId` differs (`PErr.marketMismatch`), while `RequestWithdraw` and
     `Withdraw` treat a live market with mismatched `marketId` as 0 NAV / 0 cash (zero Core CPI, burns shares,
     unlocks `CloseReceipt` rent reclaim). A resolved market closed via Core `Op 19` and re-created at the
     SAME pubkey gets a fresh `marketId` from `Dex.nextMarketId`, so it can never inherit an old pool PDA.
-/
import LeanSVM.Math
import LeanSVM.RecordAction
import LeanSVM.Verify.QueryClose
import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Token2022
import Percolator.Layout

namespace Percolator.InsuranceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Constants & Error Codes -/

def MAGIC_INS_POOL     : UInt32 := 0x50534E49         -- "INSP"
def MAGIC_INS_RECPT    : UInt32 := 0x52534E49         -- "INSR"
def DEAD_INS_SHARES    : UInt64 := 1_000              -- permanently locked dead shares (anti-ERC4626 inflation & permanent totalShares > 0!)
def TAG_INS_POOL       : UInt64 := 0x6C6F6F705F736E69 -- "ins_pool" (8 bytes little-endian)
def TAG_BUF_POOL       : UInt64 := 0x6C6F6F705F667562 -- "buf_pool" (8 bytes little-endian)
def MAX_COOLDOWN_SLOTS : UInt64 := 1_512_000          -- ≈ 7 days at 400ms/slot
def MAX_WITHDRAW_DELAY_SLOTS : UInt64 := MAX_COOLDOWN_SLOTS -- ≈ 7 days at 400ms/slot

def EVT_INS_INIT     : UInt64 := 51
def EVT_INS_DEPOSIT  : UInt64 := 52
def EVT_INS_WITHDRAW : UInt64 := 53
def EVT_INS_CLOSE    : UInt64 := 54
def EVT_INS_REQ_WITHDRAW    : UInt64 := 55
def EVT_INS_CANCEL_WITHDRAW : UInt64 := 56

namespace IErr
  def progMismatch   : UInt64 := 500
  def dexMismatch    : UInt64 := 501
  def mktMismatch    : UInt64 := 502
  def mintMismatch   : UInt64 := 503
  def poolMismatch   : UInt64 := 504
  def cooldownActive : UInt64 := 505
  def authMismatch   : UInt64 := 506
  def pdaMismatch    : UInt64 := 507
  def poolWipedOut   : UInt64 := 508
  def sharesNonzero  : UInt64 := 509
  def minSharesNotMet : UInt64 := 510
  def withdrawNotRequested  : UInt64 := 511
  def withdrawExceedsRequest : UInt64 := 512
  def withdrawTimerActive   : UInt64 := 513
  def withdrawAlreadyPending : UInt64 := 514
  def minPayoutNotMet : UInt64 := 515
end IErr

/-! ### Exact Byte Offsets: `InsPool` (168 B) & `InsReceipt` (136 B) -/

namespace InsPoolOff
  def size           : UInt64 := 168
  def magic          : UInt64 := 0   -- u32 ("INSP")
  def bump           : UInt64 := 4   -- u8  (PDA bump for ["ins_pool", mkt.key, cooldownSlots_le])
  def poolKind       : UInt64 := 5   -- u8  (0 = Insurance pool via Core Op 8/9; 1 = Buffer pool via Op 24/25)
  -- bytes 5..7: zero padding
  def cooldownSlots  : UInt64 := 8   -- u64 (anti-JIT withdraw cooldown in slots; 0 = disabled)
  def totalShares    : UInt64 := 16  -- u64 (includes DEAD_INS_SHARES once initialized!)
  def percolatorProg : UInt64 := 24  -- Pubkey (32)
  def dex            : UInt64 := 56  -- Pubkey (32)
  def market         : UInt64 := 88  -- Pubkey (32)
  def quoteMint      : UInt64 := 120 -- Pubkey (32)
  def withdrawDelaySlots : UInt64 := 152 -- u64 (queued-withdraw timer in slots; 0 = instant withdraw)
  def marketId       : UInt64 := 160 -- u64 (Core `Market.marketId` bound at `InitPool`; reincarnation guard)
end InsPoolOff

namespace InsRecOff
  def size              : UInt64 := 136
  def magic             : UInt64 := 0  -- u32 ("INSR"; permanently stamped "DEAD" on CloseReceipt)
  def lastDepositBucket : UInt64 := 4  -- u32 ((curSlot >>> 4) &&& 0xFFFFFFFF; legacy compatibility)
  def shares            : UInt64 := 8  -- u64
  def pool              : UInt64 := 16 -- Pubkey (32)
  def owner             : UInt64 := 48 -- Pubkey (32)
  def lastDepositSlot   : UInt64 := 80 -- u64 (exact full-precision deposit slot; zero truncation/wrap)
  def pendingWithdrawShares : UInt64 := 88 -- u64 (shares queued by RequestWithdraw; 0 = none)
  def withdrawUnlockSlot    : UInt64 := 96 -- u64 (slot at which the queued withdrawal unlocks)
  def startSlot             : UInt64 := 104 -- u64 (slot at which the current risk period started)
  def withdrawRequestSlot   : UInt64 := 112 -- u64 (slot of the queued RequestWithdraw; 0 = none)
  def exitCapPayout         : UInt64 := 120 -- u64 (cash NAV value of the queued shares at request time)
  def minShares             : UInt64 := 128 -- u64 (smallest share balance held during the current risk period)
end InsRecOff

theorem ins_layout_sizes_valid :
    InsPoolOff.quoteMint + 32 ≤ InsPoolOff.size ∧ InsPoolOff.size % 8 == 0 ∧
    InsRecOff.owner + 32 ≤ InsRecOff.size ∧ InsRecOff.size % 8 == 0 ∧
    InsPoolOff.withdrawDelaySlots + 8 ≤ InsPoolOff.marketId ∧ InsPoolOff.marketId + 8 ≤ InsPoolOff.size ∧
    InsRecOff.minShares + 8 ≤ InsRecOff.size := by
  decide

/-! ### Pure Share-Pool & Cash-Only Exit Formal Proofs (0 `sorry`, 0 custom axioms) -/

/-- Exact shares minted on deposit `amount` at combined NAV `nav = I + F`. -/
def insDepositMintNat (totSh nav amount : Nat) : Nat :=
  if totSh = 0 then
    amount - DEAD_INS_SHARES.toNat
  else if nav = 0 then
    0
  else
    (amount * totSh) / nav

/-- Exact cash-only pro-rata payout on burning `burnShares` against unencumbered cash `I`. -/
def insWithdrawPayoutNat (burnShares ins totSh : Nat) : Nat :=
  if totSh = 0 then 0 else (burnShares * ins) / totSh

/-- **THEOREM 1 (`firstDeposit_locks_dead_shares`)**:
    On the first deposit (`amount > DEAD_INS_SHARES`), `minted = amount - DEAD_INS_SHARES > 0`
    and `newTotalShares = nav + amount ≥ DEAD_INS_SHARES + 1 > 0` permanently locking dead shares! -/
theorem firstDeposit_locks_dead_shares (nav amount : Nat) (hAmt : amount > DEAD_INS_SHARES.toNat) :
    let minted := insDepositMintNat 0 nav amount
    let newTotSh := nav + amount
    minted > 0 ∧ minted + DEAD_INS_SHARES.toNat ≤ newTotSh ∧ DEAD_INS_SHARES.toNat ≤ newTotSh - minted := by
  dsimp only [insDepositMintNat]
  simp only [↓reduceIte]
  omega

/-- **THEOREM 2 (`subsequent_deposit_zero_dilution`)**:
    For any subsequent deposit (`totSh > 0`, `nav = I + F > 0`), floor rounding strictly favors
    existing LPs: `minted * (I + F) ≤ amount * totSh` (zero dilution even while `F > 0`!). -/
theorem subsequent_deposit_zero_dilution (totSh ins fronted amount : Nat)
    (hTot : totSh > 0) (hNav : ins + fronted > 0) :
    insDepositMintNat totSh (ins + fronted) amount * (ins + fronted) ≤ amount * totSh := by
  unfold insDepositMintNat
  have h1 : totSh ≠ 0 := by omega
  have h2 : ins + fronted ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  exact Nat.div_mul_le_self (amount * totSh) (ins + fronted)

/-- **THEOREM 3 (`withdraw_cash_only_le_I_and_liveness`)**:
    For ANY LP burning `burnShares ≤ receiptShares ≤ totSh - DEAD_INS_SHARES`:
    1. Cash-only payout NEVER exceeds unencumbered cash `I`: `payout ≤ I`.
    2. Remaining `totSh - burnShares ≥ DEAD_INS_SHARES > 0` ALWAYS — so 100% of LPs can burn
       100% of their receipt shares even when `F > 0`! -/
theorem withdraw_cash_only_le_I_and_liveness (burnShares ins totSh : Nat)
    (hLive : burnShares + DEAD_INS_SHARES.toNat ≤ totSh) :
    insWithdrawPayoutNat burnShares ins totSh ≤ ins ∧
    DEAD_INS_SHARES.toNat ≤ totSh - burnShares := by
  unfold insWithdrawPayoutNat
  have hPos : 0 < totSh := by
    have : DEAD_INS_SHARES.toNat = 1_000 := rfl
    omega
  have hNe : totSh ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]
  have hMul : burnShares * ins ≤ totSh * ins := Nat.mul_le_mul_right ins (by omega)
  have hDiv : (burnShares * ins) / totSh ≤ ins := by
    have := Nat.div_le_div_right (c := totSh) hMul
    rwa [Nat.mul_div_cancel_left ins hPos] at this
  exact ⟨hDiv, by omega⟩

/-- **THEOREM 4 (`staying_lp_cash_per_share_non_decreasing`)**:
    When a departing LP burns `b` shares (`0 < b < S`) for cash-only `payout = floor(b * I / S)`,
    the staying LPs' cash-per-share ratio NEVER decreases:
      `(I - payout) * S ≥ I * (S - b)`
    (and staying LPs keep 100% of the senior claim on `F`!). -/
theorem staying_lp_cash_per_share_non_decreasing (b ins totSh : Nat)
    (hLe : b ≤ totSh) (hPos : totSh > 0) :
    (ins - insWithdrawPayoutNat b ins totSh) * totSh ≥ ins * (totSh - b) := by
  unfold insWithdrawPayoutNat
  have hNe : totSh ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]
  have hDm : (b * ins) / totSh * totSh ≤ b * ins := Nat.div_mul_le_self (b * ins) totSh
  have hPayLe : (b * ins) / totSh ≤ ins := by
    have hMul : b * ins ≤ totSh * ins := Nat.mul_le_mul_right ins hLe
    have := Nat.div_le_div_right (c := totSh) hMul
    rwa [Nat.mul_div_cancel_left ins hPos] at this
  have h1 : (ins - (b * ins) / totSh) * totSh + (b * ins) / totSh * totSh = ins * totSh := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hPayLe]
  have h2 : ins * (totSh - b) + b * ins = ins * totSh := by
    rw [Nat.mul_comm b ins, ← Nat.mul_add, Nat.sub_add_cancel hLe]
  omega

/-! ### Runtime Helpers & Outlined CPIs -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getClockSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Reincarnation guard (Issue #54 #5): the pool's bound `marketId` must equal the live market's `marketId`. -/
def requireMarketId (pData mData : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 pData InsPoolOff.marketId) == (← loadU64 mData MktOff.marketId)) PErr.marketMismatch

def checkInsPool (pool : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) >= InsPoolOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr pool) InsPoolOff.magic) == MAGIC_INS_POOL) PErr.invalidMagic

/-- PDA seed tag by pool kind: `0` ⇒ `"ins_pool"`, otherwise `"buf_pool"`. -/
def poolTag (kind : UInt8) : UInt64 := if kind == 0 then TAG_INS_POOL else TAG_BUF_POOL
/-- Core opcode a pool kind deposits through (`0` ⇒ Op 8 `DepositInsurance`, else Op 24 `DepositBuffer`). -/
def poolDepositOp (kind : UInt8) : UInt8 := if kind == 0 then IxOp.depositInsurance else IxOp.depositBuffer
/-- Core opcode a pool kind withdraws through (`0` ⇒ Op 9, else Op 25 `WithdrawBuffer`). -/
def poolWithdrawOp (kind : UInt8) : UInt8 := if kind == 0 then IxOp.withdrawInsurance else IxOp.withdrawBuffer
/-- `Market` offset of the pool's cash bucket (`0` ⇒ `insurance`, else `buffer`). -/
def poolCashOff (kind : UInt8) : UInt64 := if kind == 0 then MktOff.insurance else MktOff.buffer
/-- `Market` offset of the pool's pinned authority (`0` ⇒ `insuranceAuth`, else `bufferAuth`). -/
def poolAuthOff (kind : UInt8) : UInt64 := if kind == 0 then MktOff.insuranceAuth else MktOff.bufferAuth

/-- Write PDA signer seeds `["ins_pool"(8B), mktKey(32B), cooldownSlots(8B), bump(1B)]` into `sbuf` (96B). -/
def writeInsPoolPdaSeeds (sbuf : Ptr) (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (bump : UInt8)
    (tag : UInt64 := TAG_INS_POOL) : SolanaM Ptr := do
  let seedsArr   := sbuf + 16
  let signersArr := sbuf + 80
  storeU64 sbuf 0 tag
  storeU8  sbuf 8 bump
  storeU64 seedsArr 0  sbuf;        storeU64 seedsArr 8  8
  storeU64 seedsArr 16 mktKeyPtr;   storeU64 seedsArr 24 32
  storeU64 seedsArr 32 cooldownPtr; storeU64 seedsArr 40 8
  storeU64 seedsArr 48 (sbuf + 8);  storeU64 seedsArr 56 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 4
  return signersArr

/-- 5-seed variant `["ins_pool", mktKey, cooldownSlots, withdrawDelaySlots, bump]` for pools with
    `withdrawDelaySlots > 0`; needs 176 B. The signer group sits at `sbuf + 80` exactly like the
    4-seed variant (tag/bump 16 | pad | signers 16 @ 80 | five seeds 80 @ 96). -/
def writeInsPoolPdaSeeds5 (sbuf : Ptr) (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delayPtr : Ptr)
    (bump : UInt8) (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let seedsArr   := sbuf + 96
  let signersArr := sbuf + 80
  storeU64 sbuf 0 tag
  storeU8  sbuf 8 bump
  storeU64 seedsArr 0  sbuf;        storeU64 seedsArr 8  8
  storeU64 seedsArr 16 mktKeyPtr;   storeU64 seedsArr 24 32
  storeU64 seedsArr 32 cooldownPtr; storeU64 seedsArr 40 8
  storeU64 seedsArr 48 delayPtr;    storeU64 seedsArr 56 8
  storeU64 seedsArr 64 (sbuf + 8);  storeU64 seedsArr 72 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 5

/-- Seed dispatcher (`sbuf` ≥ 176 B; signer group always at `sbuf + 80`): `withdrawDelaySlots = 0`
    keeps the legacy 4-seed PDA (backward-compatible addresses); `> 0` binds the delay into a
    5-seed PDA (anti-front-run). -/
def writeInsPoolPdaSeedsD (sbuf : Ptr) (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delayPtr : Ptr)
    (bump : UInt8) (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let delayVal ← loadU64 delayPtr 0
  if delayVal == 0 then
    let _ ← writeInsPoolPdaSeeds sbuf mktKeyPtr cooldownPtr bump tag
  else writeInsPoolPdaSeeds5 sbuf mktKeyPtr cooldownPtr delayPtr bump tag

/-- Invoke Solana `SystemProgram::Allocate` (opcode 8u32) with 4-seed PDA signer
    `["ins_pool"(8B), mktKey(32B), cooldownSlots(8B), bump(1B)]` to allocate `space` bytes for `pool`. -/
@[noinline] def systemAllocateInsPoolSigned (sysProg pool : AccountView) (space : UInt64)
    (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delay : UInt64) (bump : UInt8)
    (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let buf ← stackAlloc 312
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  let delayPtr := buf + 304
  storeU64 delayPtr 0 delay
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas pool 1 1
  writeAccountInfo infos pool
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  writeInsPoolPdaSeedsD sbuf mktKeyPtr cooldownPtr delayPtr bump tag
  let signersArr := sbuf + 80
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Invoke Solana `SystemProgram::Assign` (opcode 1u32) with 4-seed PDA signer
    `["ins_pool"(8B), mktKey(32B), cooldownSlots(8B), bump(1B)]` to assign ownership of `pool` to `newOwnerKeyPtr`. -/
@[noinline] def systemAssignInsPoolSigned (sysProg pool : AccountView) (newOwnerKeyPtr : Ptr)
    (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delay : UInt64) (bump : UInt8)
    (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  let delayPtr := buf + 328
  storeU64 delayPtr 0 delay
  storeU32 data 0 1
  pubkeyCopy (data + 4) newOwnerKeyPtr
  writeMeta metas pool 1 1
  writeAccountInfo infos pool
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  writeInsPoolPdaSeedsD sbuf mktKeyPtr cooldownPtr delayPtr bump tag
  let signersArr := sbuf + 80
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account unsigned CPI into Core `Percolator::DepositInsurance` (Op 8),
    forwarding top-level `owner` signature: `[dex(w), mkt(w), owner(s), srcTok(w), mint, vaultPda(w), tokProg]`. -/
@[noinline] def cpiDepositInsurance (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) (op : UInt8 := IxOp.depositInsurance) : SolanaM Unit := do
  let dex      ← loadU64 accs7Ptr 0
  let mkt      ← loadU64 accs7Ptr 8
  let owner    ← loadU64 accs7Ptr 16
  let srcTok   ← loadU64 accs7Ptr 24
  let mint     ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg  ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) owner    0 1
  writeMeta (metas + 48) srcTok   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) vaultPda 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) owner
  writeAccountInfo (infos + 168) srcTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let rc ← sysInvokeSignedC buf infos 7 0 0
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account PDA-signed CPI into Core `Percolator::WithdrawInsurance` (Op 9),
    signed by `pool` PDA `["ins_pool", mkt.key, cooldownSlots, bump]`:
    `[dex(w), mkt(w), pool(s), destTok(w), mint, vaultPda(w), tokProg]`. -/
@[noinline] def cpiWithdrawInsurance (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delayPtr : Ptr) (bump : UInt8)
    (op : UInt8 := IxOp.withdrawInsurance) (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let dex      ← loadU64 accs7Ptr 0
  let mkt      ← loadU64 accs7Ptr 8
  let pool     ← loadU64 accs7Ptr 16
  let destTok  ← loadU64 accs7Ptr 24
  let mint     ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg  ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 736
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) pool     0 1
  writeMeta (metas + 48) destTok  1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) vaultPda 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) pool
  writeAccountInfo (infos + 168) destTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  writeInsPoolPdaSeedsD sbuf mktKeyPtr cooldownPtr delayPtr bump tag
  let signersArr := sbuf + 80
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### 4 Zero-Admin-Key Instructions -/

/-- Op 0 (`InitPool`): One-shot immutable on-chain PDA creation & setup binding `InsPool` PDA
    `["ins_pool", mkt.key, cooldownSlots_le, bump]` to a Core `Market` whose `Mkt.insuranceAuth == pool.key`.
    Accounts (7): `0. pool (W)`, `1. payer (S, W)`, `2. mkt`, `3. dex`, `4. quoteMint`, `5. percProg`, `6. sysProg`.
    Ix data (`>= 18` bytes): `[0, bump:u8, cooldownSlots:u64, rentLamports:u64]`, optionally followed by
    `withdrawDelaySlots:u64` at bytes `18..26` (absent ⇒ 0). When `withdrawDelaySlots > 0` the PDA is the
    5-seed `["ins_pool", mkt.key, cooldownSlots_le, withdrawDelaySlots_le, bump]`. -/
def handleInitPool (input : Ptr) : SolanaM Unit := do
  let (pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId) ← parseStrict7 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 18) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  checkSystemProg sysProg
  SolanaM.require (!(← AccountView.isSigner pool)) PErr.invalidParams

  let bump          ← loadU8  ix.ptr 1
  let cooldownSlots ← loadU64 ix.ptr 2
  let rentLamports  ← loadU64 ix.ptr 10
  let withdrawDelaySlots ← if ix.len >= 26 then loadU64 ix.ptr 18 else pure 0
  let poolKind ← if ix.len >= 27 then loadU8 ix.ptr 26 else pure 0
  SolanaM.require (poolKind <= 1) PErr.invalidParams
  SolanaM.require (cooldownSlots <= MAX_COOLDOWN_SLOTS) PErr.invalidParams
  SolanaM.require (withdrawDelaySlots <= MAX_WITHDRAW_DELAY_SLOTS) PErr.invalidParams
  SolanaM.require (rentLamports >= 2_060_160) PErr.invalidParams

  -- Require `pool` is an uncreated System-owned 0-byte PDA (blocks re-init & dirty-buffer attacks
  -- while staying 100% immune to 1-lamport pre-funding griefing on real clusters!).
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  SolanaM.require ((← AccountView.dataLen pool) == 0) Err.accountAlreadyInitialized

  -- Verify genuine Core `Market` & `Dex` owned by `percProg` and `mkt.insuranceAuth == pool.key`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  -- Bind the exact Core `Market` instance (Issue #54 #5): a re-created market at this pubkey differs.
  let marketId ← loadU64 mData MktOff.marketId
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (AccountView.keyPtr dex)) IErr.dexMismatch
  SolanaM.require (← pubkeyEq (mData + poolAuthOff poolKind)
    (AccountView.keyPtr pool)) IErr.authMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) >= DexOff.size) Err.invalidAccountData
  let dData := AccountView.dataPtr dex
  SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (dData + DexOff.quoteMint) (AccountView.keyPtr quoteMint)) IErr.mintMismatch

  -- Create `pool` PDA on-chain via SystemProgram Transfer + PDA-signed Allocate + Assign!
  -- Combined with `!(isSigner pool)`, Agave runtime enforces exact off-curve PDA derivation
  -- `["ins_pool", mkt.key, cooldownSlots_le, bump]`, making hand-rolled `sysSha256` redundant.
  let curLam ← AccountView.lamports pool
  if curLam < rentLamports then
    systemTransfer sysProg payer pool (rentLamports - curLam)
  systemAllocateInsPoolSigned sysProg pool InsPoolOff.size (AccountView.keyPtr mkt) (ix.ptr + 2)
    withdrawDelaySlots bump (poolTag poolKind)
  systemAssignInsPoolSigned   sysProg pool progId (AccountView.keyPtr mkt) (ix.ptr + 2)
    withdrawDelaySlots bump (poolTag poolKind)

  let pData := AccountView.dataPtr pool
  zeroWords pData 0 (InsPoolOff.size >>> 3)
  storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
  storeU8  pData InsPoolOff.bump bump
  storeU8  pData InsPoolOff.poolKind poolKind
  storeU64 pData InsPoolOff.cooldownSlots cooldownSlots
  storeU64 pData InsPoolOff.totalShares 0
  storeU64 pData InsPoolOff.withdrawDelaySlots withdrawDelaySlots
  storeU64 pData InsPoolOff.marketId marketId
  pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr percProg)
  pubkeyCopy (pData + InsPoolOff.dex)            (AccountView.keyPtr dex)
  pubkeyCopy (pData + InsPoolOff.market)         (AccountView.keyPtr mkt)
  pubkeyCopy (pData + InsPoolOff.quoteMint)      (AccountView.keyPtr quoteMint)
  log64 EVT_INS_INIT cooldownSlots bump.toUInt64 withdrawDelaySlots 0

@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  if a > 0xFFFFFFFFFFFFFFFF - b then 0xFFFFFFFFFFFFFFFF else a + b

@[noinline] def depositNav (kind : UInt8) (mData : Ptr) : SolanaM UInt64 := do
  if kind == 0 then
    let ins     ← loadU64 mData MktOff.insurance
    let fronted ← loadU64 mData MktOff.insFronted
    -- Issue #252: block insurance-pool LP deposits while `insFronted > 0` so new LPs cannot suffer
    -- instant `I+F` vs `I` cash-out dilution AND cannot front-run senior repayments of `insFronted`.
    SolanaM.require (fronted == 0) PErr.nonzeroState
    pure ins
  else loadU64 mData MktOff.buffer

/-- Non-dilutive share mint for subsequent deposits (`totSh > 0`): `depositNav` enforces
    `mkt.insFronted == 0` for `kind == 0`, so `nav == I` (or `B` for `kind == 1`) fits in `UInt64`
    and `floor(amount * totSh / nav)` is exact with zero `insFronted` dilution (`#252`). -/
@[noinline] def depositMintShares (_kind : UInt8) (_mData : Ptr) (amount totSh nav : UInt64) : SolanaM UInt64 :=
  mulDiv64 amount totSh nav

/-- Peek the `poolKind` byte of the first account (`0` if absent/short); every handler re-validates the
    pool (`checkInsPool`) so a forged byte only selects a path that then fails the owner/magic checks. -/
def peekPoolKind (input : Ptr) : SolanaM UInt8 := do
  let (n, pool, _, _) ← parseIxOnly input
  if n >= 1 && (← AccountView.dataLen pool) > InsPoolOff.poolKind then
    loadU8 (AccountView.dataPtr pool) InsPoolOff.poolKind
  else pure 0

/-- Op 1 (`Deposit`): Permissionless LP deposit at liquid NAV (`I` for `kind = 0`, requiring
    `mkt.insFronted == 0` per Issue `#252`, or `B` for `kind = 1`).
    Accounts (10):
      `0. pool (W)`, `1. receipt (W)`, `2. owner (S)`, `3. dex (W)`, `4. mkt (W)`,
      `5. srcTok (W)`, `6. mint`, `7. vaultPda (W)`, `8. tokProg`, `9. percProg`.
    Ix data (9 bytes): `[1, amount:u64]`, optionally `[1, amount:u64, minShares:u64]` (≥ 17 bytes;
    the mint is checked against `minShares` BEFORE any state write or CPI). -/
def handleDepositK (kind : UInt8) (input : Ptr) : SolanaM Unit := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor pool
  let owner    ← AccountView.nextCursor receipt
  let dex      ← AccountView.nextCursor owner
  let mkt      ← AccountView.nextCursor dex
  let srcTok   ← AccountView.nextCursor mkt
  let mint     ← AccountView.nextCursor srcTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg

  requireNonDup pool; requireNonDup receipt; requireNonDup owner; requireNonDup dex; requireNonDup mkt
  requireNonDup srcTok; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
  checkInsPool pool progId
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  -- Optional slippage floor (`0` for the legacy 9-byte ix); only READ here, enforced after pricing.
  let minShares ← if ix.len >= 17 then loadU64 ix.ptr 9 else pure 0

  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (pData + InsPoolOff.dex))            IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (pData + InsPoolOff.market))         IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint)     (pData + InsPoolOff.quoteMint))      IErr.mintMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  requireMarketId pData mData
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus

  -- Read live NAV BEFORE CPI (`kind = 0` enforces `mkt.insFronted == 0` per Issue `#252`).
  let nav ← depositNav kind mData

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt

  -- Mint shares at live liquid NAV (`I` with `F == 0`, or `B`), permanently locking `DEAD_INS_SHARES`
  -- pre-existing donated `nav`) on the first deposit! Computed (and slippage-checked) BEFORE any write.
  let totSh ← loadU64 pData InsPoolOff.totalShares
  let (minted, newTotSh) ←
    if totSh == 0 then do
      SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
      let m := amount - DEAD_INS_SHARES
      let nTot ← checkedAdd64 nav amount
      pure (m, nTot)
    else do
      SolanaM.require (nav > 0) IErr.poolWipedOut
      let m ← depositMintShares kind mData amount totSh nav
      SolanaM.require (m > 0) PErr.invalidParams
      let nTot ← checkedAdd64 totSh m
      pure (m, nTot)
  SolanaM.require (minted >= minShares) IErr.minSharesNotMet

  -- Validate or fresh-initialize `InsReceipt` (zero-init on first use; dirty-buffer safe!)
  let rMagic ← loadU32 rData InsRecOff.magic
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
    zeroWords rData 0 (InsRecOff.size >>> 3)
    storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
    pubkeyCopy (rData + InsRecOff.pool)  (AccountView.keyPtr pool)
    pubkeyCopy (rData + InsRecOff.owner) (AccountView.keyPtr owner)
  else
    SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + InsRecOff.pool)  (AccountView.keyPtr pool))  IErr.poolMismatch
    SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

  let oldRecSh ← loadU64 rData InsRecOff.shares
  let oldMin ← loadU64 rData InsRecOff.minShares
  let newRecSh ← checkedAdd64 oldRecSh minted
  let curSlot  ← getClockSlot
  let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
  storeU64 pData InsPoolOff.totalShares newTotSh
  storeU64 rData InsRecOff.shares newRecSh
  storeU32 rData InsRecOff.lastDepositBucket curBucket.toUInt32
  storeU64 rData InsRecOff.lastDepositSlot curSlot
  -- Latest start slot on EVERY deposit; `minShares` tracks the smallest size of the risk period.
  storeU64 rData InsRecOff.startSlot curSlot
  let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
  storeU64 rData InsRecOff.minShares newMin

  -- CPI into Core `Op 8 DepositInsurance(amount)` (forwarding `owner` signature)
  let accs7 ← stackAlloc 56
  storeU64 accs7 0  dex
  storeU64 accs7 8  mkt
  storeU64 accs7 16 owner
  storeU64 accs7 24 srcTok
  storeU64 accs7 32 mint
  storeU64 accs7 40 vaultPda
  storeU64 accs7 48 tokProg
  cpiDepositInsurance percProg accs7 amount
    (poolDepositOp kind)
  log64 EVT_INS_DEPOSIT amount minted newTotSh nav

inductive WithdrawPos where
  | pool | receipt | owner | dex | mkt | dest | mint | vault | token | core

/-- Pure read bundle for Op 2 (`Withdraw`), collected entirely inside `withdrawQuery`. -/
structure WithdrawRead where
  burn : UInt64
  minPayout : UInt64
  curSh : UInt64
  totSh : UInt64
  cd : UInt64
  depSlot : UInt64
  delay : UInt64
  pendingSh : UInt64
  oldReqSlot : UInt64
  unlockSlot : UInt64
  exitCap : UInt64
  oldMin : UInt64
  ins : UInt64
  bump : UInt8
  wDex : Bool
  wMkt : Bool
  wDest : Bool
  wVault : Bool
  tokOk : Bool

/-- Pure post-clock plan for Op 2 (`Withdraw`), produced inside `withdrawCompute`. -/
structure WithdrawPlan where
  payout : UInt64
  capLimit : UInt64
  newTotSh : UInt64
  newRecSh : UInt64
  newMin : UInt64
  newPending : UInt64
  newReqSlot : UInt64
  newUnlock : UInt64
  newCap : UInt64

section WithdrawScalar
open LeanSVM.Verify.Query

@[inline] def queryIsTokenProg (i : WithdrawPos) : LeanSVM.Verify.Query WithdrawPos 9 Bool where
  run p := do
    let k := AccountView.keyPtr (p.slot i)
    let isSpl ← LeanSVM.Token2022.keyIsSplToken k
    let is2022 ← LeanSVM.Token2022.keyIsToken2022 k
    return isSpl || is2022
  eval x := .ok (decide (x.key i = LeanSVM.Verify.splTokenProgId ∨
    x.key i = LeanSVM.Verify.splToken2022ProgId))
  bounded _ := True
  valid h _ := by
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, result]
    rw [(LeanSVM.Verify.Token2022Specs.keyIsSplToken_spec ..).mpr ⟨rfl, rfl⟩]
    dsimp only
    rw [(LeanSVM.Verify.Token2022Specs.keyIsToken2022_spec ..).mpr ⟨rfl, rfl⟩]
    have hk := h.key (.account i) trivial
    dsimp only [Key.ptr, Key.get] at hk
    rw [hk, Bool.decide_or]

@[inline] def mkWithdrawPlan (a : WithdrawRead) (capLimit livePayout : UInt64) : WithdrawPlan :=
  let payout := if livePayout <= capLimit then livePayout else capLimit
  let newRecSh := a.curSh - a.burn
  let newMin := if newRecSh == 0 then 0 else if a.oldMin <= newRecSh then a.oldMin else newRecSh
  let newTotSh := a.totSh - a.burn
  let newPending := if a.delay > 0 then a.pendingSh - a.burn else a.pendingSh
  let newReqSlot := if a.delay > 0 && newPending == 0 then 0 else a.oldReqSlot
  let newUnlock := if a.delay > 0 && newPending == 0 then 0 else a.unlockSlot
  let newCap := if a.delay > 0 then (if newPending == 0 then 0 else a.exitCap - capLimit) else a.exitCap
  ⟨payout, capLimit, newTotSh, newRecSh, newMin, newPending, newReqSlot, newUnlock, newCap⟩

@[inline] def withdrawComputeSpec (a : WithdrawRead) (slot : UInt64) : Scalar WithdrawPlan := do
  Scalar.when (a.cd > 0) do
    let cdUnlock ← Scalar.add a.depSlot a.cd
    Scalar.require (slot >= cdUnlock) IErr.cooldownActive
  let capLimit ← Scalar.ite (a.delay > 0)
    (do
      Scalar.require (a.pendingSh > 0) IErr.withdrawNotRequested
      Scalar.require (a.burn <= a.pendingSh) IErr.withdrawExceedsRequest
      Scalar.require (slot >= a.unlockSlot) IErr.withdrawTimerActive
      Scalar.mulDiv a.burn a.exitCap a.pendingSh)
    (Pure.pure 0xFFFFFFFFFFFFFFFF)
  let livePayout ← Scalar.mulDiv a.burn a.ins a.totSh
  let plan := mkWithdrawPlan a capLimit livePayout
  Scalar.require (plan.payout >= a.minPayout) IErr.minPayoutNotMet
  Scalar.when (plan.payout > 0) do
    Scalar.require a.wDex Err.invalidAccountData
    Scalar.require a.wMkt Err.invalidAccountData
    Scalar.require a.wDest Err.invalidAccountData
    Scalar.require a.wVault Err.invalidAccountData
    Scalar.require a.tokOk PErr.invalidTokenProg
  return plan

@[inline] def withdrawComputeRun (a : WithdrawRead) (slot : UInt64) : SolanaM WithdrawPlan := do
  let _ ← if a.cd > 0 then do
    let cdUnlock ← checkedAdd64 a.depSlot a.cd
    SolanaM.require (slot >= cdUnlock) IErr.cooldownActive
  else Pure.pure ()
  let capLimit ← if a.delay > 0 then do
    SolanaM.require (a.pendingSh > 0) IErr.withdrawNotRequested
    SolanaM.require (a.burn <= a.pendingSh) IErr.withdrawExceedsRequest
    SolanaM.require (slot >= a.unlockSlot) IErr.withdrawTimerActive
    mulDiv64 a.burn a.exitCap a.pendingSh
  else Pure.pure 0xFFFFFFFFFFFFFFFF
  let livePayout ← mulDiv64 a.burn a.ins a.totSh
  let plan := mkWithdrawPlan a capLimit livePayout
  SolanaM.require (plan.payout >= a.minPayout) IErr.minPayoutNotMet
  let _ ← if plan.payout > 0 then do
    SolanaM.require a.wDex Err.invalidAccountData
    SolanaM.require a.wMkt Err.invalidAccountData
    SolanaM.require a.wDest Err.invalidAccountData
    SolanaM.require a.wVault Err.invalidAccountData
    SolanaM.require a.tokOk PErr.invalidTokenProg
  else Pure.pure ()
  return plan

private theorem withdrawCompute_run_eq (a : WithdrawRead) (slot : UInt64) :
    (withdrawComputeSpec a slot).run = withdrawComputeRun a slot := by
  have hAssoc : ∀ {α β γ} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      (m.bind f).bind g = m.bind (fun x => (f x).bind g) := by
    intro α β γ m f g
    funext s
    dsimp only [SolanaM.bind]
    cases m s
    all_goals rfl
  have hPure : ∀ {α β} (x : α) (f : α → SolanaM β), (SolanaM.pure x).bind f = f x :=
    fun _ _ => rfl
  have hIte : ∀ {α β} (p : Prop) [Decidable p] (t e : SolanaM α) (f : α → SolanaM β),
      (if p then t else e).bind f = if p then t.bind f else e.bind f := by
    intro α β p _ t e f
    split
    all_goals rfl
  simp only [withdrawComputeSpec, withdrawComputeRun, Scalar.when, Scalar.ite, Scalar.require,
    Scalar.add, Scalar.mulDiv, Scalar.bind, Scalar.pure, Bind.bind, Pure.pure, decide_eq_true_eq,
    hIte, hAssoc, hPure]

@[inline] def withdrawCompute (a : WithdrawRead) (slot : UInt64) : Scalar WithdrawPlan :=
  ⟨withdrawComputeRun a slot, (withdrawComputeSpec a slot).eval,
    fun s => withdrawCompute_run_eq a slot ▸ (withdrawComputeSpec a slot).valid s⟩

end WithdrawScalar

open WithdrawPos LeanSVM.Verify.Query in
@[inline] def withdrawQuery (kind : UInt8) : LeanSVM.Verify.Query WithdrawPos 9 WithdrawRead := do
  check (!(← same (.account pool) (.account receipt))) PErr.aliasedAccounts
  check (← writable pool) Err.invalidAccountData
  check (← writable receipt) Err.invalidAccountData
  check (← signer owner) Err.missingRequiredSignature
  specialize (do
    check (← same (.owner pool) .program) Err.illegalOwner
    check ((← size pool) >= InsPoolOff.size) Err.invalidAccountData
    check ((← tag pool InsPoolOff.magic) == MAGIC_INS_POOL) PErr.invalidMagic)
    (fun p => checkInsPool (p.slot pool) p.pid) rfl
  check (← same (.account core) (.field pool InsPoolOff.percolatorProg)) IErr.progMismatch
  check (← same (.account dex) (.field pool InsPoolOff.dex)) IErr.dexMismatch
  check (← same (.account mkt) (.field pool InsPoolOff.market)) IErr.mktMismatch
  check (← same (.account mint) (.field pool InsPoolOff.quoteMint)) IErr.mintMismatch
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == InsRecOff.size) Err.invalidAccountData
  check ((← tag receipt InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  check (← same (.field receipt InsRecOff.pool) (.account pool)) IErr.poolMismatch
  check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch
  let burn ← arg 1
  let ixL ← ixLen
  check (ixL == 9 || ixL >= 17) Err.invalidInstructionData
  let minPayout ← branch (ixL >= 17) (argAt 9) (Pure.pure 0)
  check (burn > 0) PErr.invalidParams
  let curSh ← word receipt InsRecOff.shares
  let totSh ← word pool InsPoolOff.totalShares
  check (curSh <= totSh) PErr.nonzeroState
  check (burn <= curSh) PErr.insufficientFunds
  check (totSh > 0) PErr.nonzeroState
  let cd ← word pool InsPoolOff.cooldownSlots
  let depSlot ← word receipt InsRecOff.lastDepositSlot
  let delay ← word pool InsPoolOff.withdrawDelaySlots
  let pendingSh ← word receipt InsRecOff.pendingWithdrawShares
  let oldReqSlot ← word receipt InsRecOff.withdrawRequestSlot
  let unlockSlot ← word receipt InsRecOff.withdrawUnlockSlot
  let exitCap ← word receipt InsRecOff.exitCapPayout
  let oldMin ← word receipt InsRecOff.minShares
  let bump ← byte pool InsPoolOff.bump
  let ins ← branch ((← same (.owner mkt) (.account core)) && (← size mkt) >= MktOff.size)
    (do
      branch ((← tag mkt MktOff.magic) == MAGIC_MARKET &&
          (← word mkt MktOff.marketId) == (← word pool InsPoolOff.marketId))
        (word mkt (poolCashOff kind))
        (Pure.pure 0))
    (Pure.pure 0)
  let wDex ← writable dex
  let wMkt ← writable mkt
  let wDest ← writable dest
  let wVault ← writable vault
  let tokOk ← queryIsTokenProg token
  return ⟨burn, minPayout, curSh, totSh, cd, depSlot, delay, pendingSh, oldReqSlot, unlockSlot, exitCap,
    oldMin, ins, bump, wDex, wMkt, wDest, wVault, tokOk⟩

@[inline] def withdrawPoolWrites (_a : WithdrawRead) (_slot : UInt64) (b : WithdrawPlan) :
    LeanSVM.Writes :=
  .put InsPoolOff.totalShares b.newTotSh .nil

@[inline] def withdrawReceiptWrites (_a : WithdrawRead) (_slot : UInt64) (b : WithdrawPlan) :
    LeanSVM.Writes :=
  .put InsRecOff.shares b.newRecSh <| .put InsRecOff.minShares b.newMin <|
  .put InsRecOff.pendingWithdrawShares b.newPending <| .put InsRecOff.withdrawRequestSlot b.newReqSlot <|
  .put InsRecOff.withdrawUnlockSlot b.newUnlock <| .put InsRecOff.exitCapPayout b.newCap .nil

@[inline] def withdrawAfter (kind : UInt8) (a : WithdrawRead) (_slot : UInt64) (b : WithdrawPlan)
    (p : LeanSVM.Verify.Query.Cursor WithdrawPos) : SolanaM Unit := do
  if b.payout > 0 then
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  (p.slot .dex)
    storeU64 accs7 8  (p.slot .mkt)
    storeU64 accs7 16 (p.slot .pool)
    storeU64 accs7 24 (p.slot .dest)
    storeU64 accs7 32 (p.slot .mint)
    storeU64 accs7 40 (p.slot .vault)
    storeU64 accs7 48 (p.slot .token)
    cpiWithdrawInsurance (p.slot .core) accs7 b.payout (AccountView.keyPtr (p.slot .mkt))
      (AccountView.dataPtr (p.slot .pool) + InsPoolOff.cooldownSlots)
      (AccountView.dataPtr (p.slot .pool) + InsPoolOff.withdrawDelaySlots)
      a.bump (poolWithdrawOp kind) (poolTag kind)
  log64 EVT_INS_WITHDRAW a.burn b.payout b.newTotSh a.ins

@[inline] def withdrawAction (kind : UInt8) :
    LeanSVM.Verify.Query.CpiUpdate2 WithdrawPos 9 WithdrawRead WithdrawPlan where
  first := .pool
  second := .receipt
  read := withdrawQuery kind
  compute := withdrawCompute
  fields₁ := withdrawPoolWrites
  fields₂ := withdrawReceiptWrites
  after := withdrawAfter kind

/-- Op 2 (`Withdraw`): Permissionless LP share burn for cash-only pro-rata payout against live
    unencumbered `mkt.insurance` (`I`), working at ANY time — EVEN when `mkt.insFronted > 0`!
    Accounts (10):
      `0. pool (W)`, `1. receipt (W)`, `2. owner (S)`, `3. dex (W)`, `4. mkt (W)`,
      `5. destTok (W)`, `6. mint`, `7. vaultPda (W)`, `8. tokProg`, `9. percProg`.
    Ix data (9 bytes): `[2, burnShares:u64]`, optionally `[2, burnShares:u64, minPayout:u64]` (≥ 17 bytes).
    When `pool.withdrawDelaySlots > 0` the burn must be covered by a matured `RequestWithdraw`. -/
def handleWithdrawK (kind : UInt8) (input : Ptr) : SolanaM Unit := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor pool
  let owner    ← AccountView.nextCursor receipt
  let dex      ← AccountView.nextCursor owner
  let mkt      ← AccountView.nextCursor dex
  let destTok  ← AccountView.nextCursor mkt
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg
  requireNonDup pool
  requireNonDup receipt
  requireNonDup owner
  requireNonDup dex
  requireNonDup mkt
  requireNonDup destTok
  requireNonDup mint
  requireNonDup vaultPda
  requireNonDup tokProg
  requireNonDup percProg
  let slot (i : WithdrawPos) := match i with
    | .pool => pool
    | .receipt => receipt
    | .owner => owner
    | .dex => dex
    | .mkt => mkt
    | .dest => destTok
    | .mint => mint
    | .vault => vaultPda
    | .token => tokProg
    | .core => percProg
  (withdrawAction kind).run getClockSlot ⟨slot, ix, progId⟩

inductive ClosePos where
  | receipt | owner

open ClosePos LeanSVM.Verify.Query in
@[inline] def closeQuery : LeanSVM.Verify.Query ClosePos 1 Unit := do
  check (!(← same (.account receipt) (.account owner))) PErr.aliasedAccounts
  check (← writable receipt) Err.invalidAccountData
  check (← writable owner) Err.invalidAccountData
  check (← signer owner) Err.missingRequiredSignature
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == InsRecOff.size) Err.invalidAccountData
  check ((← tag receipt InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch
  check ((← word receipt InsRecOff.shares) == 0) IErr.sharesNonzero

@[inline] def closeWrites : LeanSVM.Writes :=
  .put 128 0 <| .put 120 0 <| .put 112 0 <| .put 104 0 <|
  .put 96 0 <| .put 88 0 <| .put 80 0 <| .put 72 0 <|
  .put 64 0 <| .put 56 0 <| .put 48 0 <| .put 40 0 <|
  .put 32 0 <| .put 24 0 <| .put 16 0 <| .put 8 0 <|
  .put 0 MAGIC_CLOSED.toUInt64 .nil

@[inline] def closeAction : LeanSVM.Verify.Query.Close ClosePos 1 Unit Unit where
  target := .receipt
  dest := .owner
  read := closeQuery
  compute := fun _ _ => ⟨Pure.pure (), .ok (), fun _ => rfl⟩
  fields := fun _ _ _ => closeWrites
  event := fun _ _ _ lam => ⟨EVT_INS_CLOSE, lam, 0, 0, 0⟩

/-- Op 3 (`CloseReceipt`): Permanently close an empty (`shares == 0`) `InsReceipt`,
    zeroing all bytes, stamping `MAGIC_CLOSED` ("DEAD"), and refunding 100% rent to `owner`.
    Accounts (2): `0. receipt (W)`, `1. owner (W, S)`.
    Ix data (1 byte): `[3]`. -/
def handleCloseReceipt (input : Ptr) : SolanaM Unit := do
  let (receipt, owner, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
  let slot (i : ClosePos) := match i with
    | .receipt => receipt
    | .owner => owner
  closeAction.runNoClock ⟨slot, ix, progId⟩

inductive Pos where
  | pool | receipt | owner | mkt
open LeanSVM.Verify (Query)
open Pos LeanSVM.Verify.Query in
@[inline] def navQuote (kind : UInt8) : Query Pos 9 UInt64 :=
  branch (kind == 0)
    (do
      let ins ← word mkt MktOff.insurance
      let fronted ← word mkt MktOff.insFronted
      Pure.pure (satAdd64 ins fronted))
    (word mkt MktOff.buffer)

/-- Live cash NAV a queued exit is priced at: saturating `I + F` for an insurance pool, `B` for a buffer pool. -/
@[noinline] def requestNav (kind : UInt8) (mData : Ptr) : SolanaM UInt64 := do
  if kind == 0 then
    let ins ← loadU64 mData MktOff.insurance
    let fronted ← loadU64 mData MktOff.insFronted
    pure (satAdd64 ins fronted)
  else loadU64 mData MktOff.buffer

open Pos LeanSVM.Verify.Query in
@[inline] def quote (kind : UInt8) : Query Pos 9 (UInt64 × UInt64 × UInt64) := do
  check (← writable receipt) Err.invalidAccountData
  check (← signer owner) Err.missingRequiredSignature
  specialize (do
    check (← same (.owner pool) .program) Err.illegalOwner
    check ((← size pool) >= InsPoolOff.size) Err.invalidAccountData
    check ((← tag pool InsPoolOff.magic) == MAGIC_INS_POOL) PErr.invalidMagic)
    (fun p => checkInsPool (p.slot pool) p.pid) rfl
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == InsRecOff.size) Err.invalidAccountData
  check ((← tag receipt InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  check (← same (.field receipt InsRecOff.pool) (.account pool)) IErr.poolMismatch
  check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch
  let reqShares ← arg 1
  check (reqShares > 0) PErr.invalidParams
  let curSh ← word receipt InsRecOff.shares
  let delay ← word pool InsPoolOff.withdrawDelaySlots
  check (delay > 0) PErr.invalidParams
  check (← same (.account mkt) (.field pool InsPoolOff.market)) IErr.mktMismatch
  let totSh ← word pool InsPoolOff.totalShares
  check (totSh > 0) PErr.nonzeroState
  check (reqShares <= curSh) PErr.insufficientFunds
  check ((← word receipt InsRecOff.pendingWithdrawShares) == 0) IErr.withdrawAlreadyPending
  let navAtReq ← branch ((← same (.owner mkt) (.field pool InsPoolOff.percolatorProg)) &&
      (← size mkt) >= MktOff.size)
    (do
      branch ((← tag mkt MktOff.magic) == MAGIC_MARKET &&
          (← word mkt MktOff.marketId) == (← word pool InsPoolOff.marketId))
        (Query.specialize (navQuote kind)
          (fun p => requestNav kind (AccountView.dataPtr (p.slot mkt))) rfl)
        (Pure.pure 0))
    (Pure.pure 0)
  let capPayout ← mulDiv reqShares navAtReq totSh
  return (reqShares, delay, capPayout)

@[inline] def requestAction (kind : UInt8) : Query.Update Pos 9 (UInt64 × UInt64 × UInt64) UInt64 where
  target := .receipt
  read := quote kind
  compute := fun q slot => .add slot q.2.1
  fields := fun q slot unlock =>
    .put InsRecOff.pendingWithdrawShares q.1 <| .put InsRecOff.withdrawRequestSlot slot <|
    .put InsRecOff.withdrawUnlockSlot unlock <| .put InsRecOff.exitCapPayout q.2.2 .nil
  event := fun q slot unlock => ⟨EVT_INS_REQ_WITHDRAW, q.1, unlock, q.2.2, slot⟩

/-- Op 4 (`RequestWithdraw`): queue `reqShares` for withdrawal after `pool.withdrawDelaySlots`.
    Shares are NOT burned: the LP stays fully exposed to losses during `[curSlot, unlockSlot)`.
    Snapshots `exitCapPayout = floor(reqShares * (I + F) / totalShares)` so later fee yield is capped.
    Accounts (4): `0. pool`, `1. receipt (W)`, `2. owner (S)`, `3. mkt`.
    Ix data (`>= 9` bytes): `[4, reqShares:u64]`. -/
def handleRequestWithdrawK (kind : UInt8) (input : Ptr) : SolanaM Unit := do
  let (pool, receipt, owner, mkt, ix, progId) ← parseStrict4 input PErr.aliasedAccounts
  let slot (i : Pos) := match i with
    | .pool => pool
    | .receipt => receipt
    | .owner => owner
    | .mkt => mkt
  (requestAction kind).run getClockSlot ⟨slot, ix, progId⟩

/-- Op 5 (`CancelWithdraw`): clear a queued withdrawal and restart the risk-reward clock
    (`startSlot := curSlot`). Accounts (2): `0. receipt (W)`, `1. owner (S)`.
    Ix data (`>= 1` byte): `[5]`. -/
@[inline] def cancelAction : RecordAction where
  size := InsRecOff.size
  magic := MAGIC_INS_RECPT
  authority := InsRecOff.owner
  aliasErr := PErr.aliasedAccounts
  magicErr := PErr.invalidMagic
  authErr := PErr.ownerMismatch
  event := EVT_INS_CANCEL_WITHDRAW
  fields := fun slot =>
    .put InsRecOff.pendingWithdrawShares 0 <| .put InsRecOff.withdrawRequestSlot 0 <|
    .put InsRecOff.withdrawUnlockSlot 0 <| .put InsRecOff.exitCapPayout 0 <| .put InsRecOff.startSlot slot .nil

def handleCancelWithdraw (input : Ptr) : SolanaM Unit :=
  cancelAction.runEntry getClockSlot input

def handleDeposit (input : Ptr) : SolanaM Unit := do handleDepositK (← peekPoolKind input) input
def handleWithdraw (input : Ptr) : SolanaM Unit := do handleWithdrawK (← peekPoolKind input) input
def handleRequestWithdraw (input : Ptr) : SolanaM Unit := do
  handleRequestWithdrawK (← peekPoolKind input) input

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitPool input
  else if op == 1 then handleDeposit input
  else if op == 2 then handleWithdraw input
  else if op == 3 then handleCloseReceipt input
  else if op == 4 then handleRequestWithdraw input
  else if op == 5 then handleCancelWithdraw input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.InsuranceModule
