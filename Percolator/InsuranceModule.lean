/-
  Percolator.InsuranceModule
  Formally verified, standalone, zero-admin-key Insurance LP Share-Pool Program
  for `percolator-lean` (`insurance_module.so`).

  Design:
  1. `CreateMarket` in Core `Percolator.Program` immutably pins `Mkt.insuranceAuth = poolPda`,
     where `poolPda = PDA(["ins_pool", mkt.key], insModuleProg)`.
  2. `InitPool` (Op 0): One-shot immutable setup verifying `pool` is the exact off-curve PDA
     `SHA-256("ins_pool" || mkt.key || bump || selfProg || "ProgramDerivedAddress")`, owned by
     this program, fresh (`magic == 0`), and bound to genuine Core `(dex, mkt, quoteMint)` with
     `mkt.insuranceAuth == pool.key`.
  3. `Deposit` (Op 1): Permissionless LP deposit at ANY time — EVEN when `mkt.insFronted > 0`!
     - Reads live combined NAV `I + F` (`mkt.insurance + mkt.insFronted`) BEFORE CPI.
     - First deposit locks `DEAD_INS_SHARES = 1_000` (plus any pre-existing donated `I + F`),
       defeating ERC-4626 donation inflation AND guaranteeing `pool.totalShares >= 1_000 > 0` forever.
     - Subsequent deposits mint `floor(amount * totalShares / (I + F))` (zero dilution!).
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
-/
import LeanSVM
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
def MAX_COOLDOWN_SLOTS : UInt64 := 1_512_000          -- ≈ 7 days at 400ms/slot

def EVT_INS_INIT     : UInt64 := 51
def EVT_INS_DEPOSIT  : UInt64 := 52
def EVT_INS_WITHDRAW : UInt64 := 53
def EVT_INS_CLOSE    : UInt64 := 54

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
end IErr

/-! ### Exact Byte Offsets: `InsPool` (152 B) & `InsReceipt` (88 B) -/

namespace InsPoolOff
  def size           : UInt64 := 152
  def magic          : UInt64 := 0   -- u32 ("INSP")
  def bump           : UInt64 := 4   -- u8  (PDA bump for ["ins_pool", mkt.key])
  -- bytes 5..7: zero padding
  def cooldownSlots  : UInt64 := 8   -- u64 (anti-JIT withdraw cooldown in slots; 0 = disabled)
  def totalShares    : UInt64 := 16  -- u64 (includes DEAD_INS_SHARES once initialized!)
  def percolatorProg : UInt64 := 24  -- Pubkey (32)
  def dex            : UInt64 := 56  -- Pubkey (32)
  def market         : UInt64 := 88  -- Pubkey (32)
  def quoteMint      : UInt64 := 120 -- Pubkey (32)
end InsPoolOff

namespace InsRecOff
  def size              : UInt64 := 88
  def magic             : UInt64 := 0  -- u32 ("INSR"; permanently stamped "DEAD" on CloseReceipt)
  def lastDepositBucket : UInt64 := 4  -- u32 ((curSlot >>> 4) &&& 0xFFFFFFFF)
  def shares            : UInt64 := 8  -- u64
  def pool              : UInt64 := 16 -- Pubkey (32)
  def owner             : UInt64 := 48 -- Pubkey (32)
  -- bytes 80..87: zero padding
end InsRecOff

theorem ins_layout_sizes_valid :
    InsPoolOff.quoteMint + 32 ≤ InsPoolOff.size ∧ InsPoolOff.size % 8 == 0 ∧
    InsRecOff.owner + 32 ≤ InsRecOff.size ∧ InsRecOff.size % 8 == 0 := by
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

def checkInsPool (pool : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) >= InsPoolOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr pool) InsPoolOff.magic) == MAGIC_INS_POOL) PErr.invalidMagic

/-- Write PDA signer seeds `["ins_pool"(8B), mktKey(32B), bump(1B)]` into `sbuf` (80B). -/
def writeInsPoolPdaSeeds (sbuf : Ptr) (mktKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 16
  let signersArr := sbuf + 64
  storeU64 sbuf 0 TAG_INS_POOL
  storeU8  sbuf 8 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  8
  storeU64 seedsArr 16 mktKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 8); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- Invoke Solana `SystemProgram::Allocate` (opcode 8u32) with 3-seed PDA signer
    `["ins_pool"(8B), mktKey(32B), bump(1B)]` to allocate `space` bytes for `pool`. -/
@[noinline] def systemAllocateInsPoolSigned (sysProg pool : AccountView) (space : UInt64)
    (mktKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 208
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas pool 1 1
  writeAccountInfo infos pool
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let signersArr ← writeInsPoolPdaSeeds sbuf mktKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Invoke Solana `SystemProgram::Assign` (opcode 1u32) with 3-seed PDA signer
    `["ins_pool"(8B), mktKey(32B), bump(1B)]` to assign ownership of `pool` to `newOwnerKeyPtr`. -/
@[noinline] def systemAssignInsPoolSigned (sysProg pool : AccountView) (newOwnerKeyPtr : Ptr)
    (mktKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 232
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  storeU32 data 0 1
  pubkeyCopy (data + 4) newOwnerKeyPtr
  writeMeta metas pool 1 1
  writeAccountInfo infos pool
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let signersArr ← writeInsPoolPdaSeeds sbuf mktKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account unsigned CPI into Core `Percolator::DepositInsurance` (Op 8),
    forwarding top-level `owner` signature: `[dex(w), mkt(w), owner(s), srcTok(w), mint, vaultPda(w), tokProg]`. -/
@[noinline] def cpiDepositInsurance (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) : SolanaM Unit := do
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
  storeU8  data 0 IxOp.depositInsurance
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
    signed by `pool` PDA `["ins_pool", mkt.key, bump]`:
    `[dex(w), mkt(w), pool(s), destTok(w), mint, vaultPda(w), tokProg]`. -/
@[noinline] def cpiWithdrawInsurance (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) (mktKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let dex      ← loadU64 accs7Ptr 0
  let mkt      ← loadU64 accs7Ptr 8
  let pool     ← loadU64 accs7Ptr 16
  let destTok  ← loadU64 accs7Ptr 24
  let mint     ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg  ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 640
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.withdrawInsurance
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
  let signersArr ← writeInsPoolPdaSeeds sbuf mktKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### 4 Zero-Admin-Key Instructions -/

/-- Op 0 (`InitPool`): One-shot immutable on-chain PDA creation & setup binding `InsPool` PDA
    `["ins_pool", mkt.key, bump]` to a Core `Market` whose `Mkt.insuranceAuth == pool.key`.
    Accounts (7): `0. pool (W)`, `1. payer (S, W)`, `2. mkt`, `3. dex`, `4. quoteMint`, `5. percProg`, `6. sysProg`.
    Ix data (`>= 18` bytes): `[0, bump:u8, cooldownSlots:u64, rentLamports:u64]`. -/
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
  SolanaM.require (cooldownSlots <= MAX_COOLDOWN_SLOTS) PErr.invalidParams
  SolanaM.require (rentLamports >= 2_039_280) PErr.invalidParams

  -- Require `pool` is an uncreated System-owned 0-byte PDA (blocks re-init & dirty-buffer attacks
  -- while staying 100% immune to 1-lamport pre-funding griefing on real clusters!).
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  SolanaM.require ((← AccountView.dataLen pool) == 0) Err.accountAlreadyInitialized

  -- Verify genuine Core `Market` & `Dex` owned by `percProg` and `mkt.insuranceAuth == pool.key`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (AccountView.keyPtr dex)) IErr.dexMismatch
  SolanaM.require (← pubkeyEq (mData + MktOff.insuranceAuth) (AccountView.keyPtr pool)) IErr.authMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) >= DexOff.size) Err.invalidAccountData
  let dData := AccountView.dataPtr dex
  SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (dData + DexOff.quoteMint) (AccountView.keyPtr quoteMint)) IErr.mintMismatch

  -- Create `pool` PDA on-chain via SystemProgram Transfer + PDA-signed Allocate + Assign!
  -- Combined with `!(isSigner pool)`, Agave runtime enforces exact off-curve PDA derivation
  -- `["ins_pool", mkt.key, bump]`, making hand-rolled `sysSha256` redundant.
  let curLam ← AccountView.lamports pool
  if curLam < rentLamports then
    systemTransfer sysProg payer pool (rentLamports - curLam)
  systemAllocateInsPoolSigned sysProg pool InsPoolOff.size (AccountView.keyPtr mkt) bump
  systemAssignInsPoolSigned   sysProg pool progId (AccountView.keyPtr mkt) bump

  let pData := AccountView.dataPtr pool
  zeroWords pData 0 (InsPoolOff.size >>> 3)
  storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
  storeU8  pData InsPoolOff.bump bump
  storeU64 pData InsPoolOff.cooldownSlots cooldownSlots
  storeU64 pData InsPoolOff.totalShares 0
  pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr percProg)
  pubkeyCopy (pData + InsPoolOff.dex)            (AccountView.keyPtr dex)
  pubkeyCopy (pData + InsPoolOff.market)         (AccountView.keyPtr mkt)
  pubkeyCopy (pData + InsPoolOff.quoteMint)      (AccountView.keyPtr quoteMint)
  log64 EVT_INS_INIT cooldownSlots bump.toUInt64 0 0

/-- Op 1 (`Deposit`): Permissionless LP deposit at combined NAV `I + F`, working at ANY time
    (even when `mkt.insFronted > 0`!).
    Accounts (10):
      `0. pool (W)`, `1. receipt (W)`, `2. owner (S)`, `3. dex (W)`, `4. mkt (W)`,
      `5. srcTok (W)`, `6. mint`, `7. vaultPda (W)`, `8. tokProg`, `9. percProg`.
    Ix data (9 bytes): `[1, amount:u64]`. -/
def handleDeposit (input : Ptr) : SolanaM Unit := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 9) Err.invalidInstructionData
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
  checkTokenProg tokProg

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams

  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (pData + InsPoolOff.dex))            IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (pData + InsPoolOff.market))         IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint)     (pData + InsPoolOff.quoteMint))      IErr.mintMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require ((← loadU8 mData MktOff.status) != STATUS_TOMBSTONED) PErr.invalidStatus

  -- Read live combined NAV `I + F` BEFORE CPI!
  let ins     ← loadU64 mData MktOff.insurance
  let fronted ← loadU64 mData MktOff.insFronted
  let nav     ← checkedAdd64 ins fronted

  -- Validate or fresh-initialize `InsReceipt` (zero-init on first use; dirty-buffer safe!)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  let rMagic ← loadU32 rData InsRecOff.magic
  if rMagic == 0 then
    zeroWords rData 0 (InsRecOff.size >>> 3)
    storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
    pubkeyCopy (rData + InsRecOff.pool)  (AccountView.keyPtr pool)
    pubkeyCopy (rData + InsRecOff.owner) (AccountView.keyPtr owner)
  else
    SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + InsRecOff.pool)  (AccountView.keyPtr pool))  IErr.poolMismatch
    SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

  -- Mint shares at combined NAV `I + F`, permanently locking `DEAD_INS_SHARES` (and any
  -- pre-existing donated `nav`) on the first deposit!
  let totSh ← loadU64 pData InsPoolOff.totalShares
  let (minted, newTotSh) ←
    if totSh == 0 then do
      SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
      let m := amount - DEAD_INS_SHARES
      let nTot ← checkedAdd64 nav amount
      pure (m, nTot)
    else do
      SolanaM.require (nav > 0) IErr.poolWipedOut
      let m ← mulDiv64 amount totSh nav
      SolanaM.require (m > 0) PErr.invalidParams
      let nTot ← checkedAdd64 totSh m
      pure (m, nTot)

  let newRecSh ← checkedAdd64 (← loadU64 rData InsRecOff.shares) minted
  let curSlot  ← getClockSlot
  let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
  storeU64 pData InsPoolOff.totalShares newTotSh
  storeU64 rData InsRecOff.shares newRecSh
  storeU32 rData InsRecOff.lastDepositBucket curBucket.toUInt32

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
  log64 EVT_INS_DEPOSIT amount minted newTotSh nav

/-- Op 2 (`Withdraw`): Permissionless LP share burn for cash-only pro-rata payout against live
    unencumbered `mkt.insurance` (`I`), working at ANY time — EVEN when `mkt.insFronted > 0`!
    Accounts (10):
      `0. pool (W)`, `1. receipt (W)`, `2. owner (S)`, `3. dex (W)`, `4. mkt (W)`,
      `5. destTok (W)`, `6. mint`, `7. vaultPda (W)`, `8. tokProg`, `9. percProg`.
    Ix data (9 bytes): `[2, burnShares:u64]`. -/
def handleWithdraw (input : Ptr) : SolanaM Unit := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 9) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor pool
  let owner    ← AccountView.nextCursor receipt
  let dex      ← AccountView.nextCursor owner
  let mkt      ← AccountView.nextCursor dex
  let destTok  ← AccountView.nextCursor mkt
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg

  requireNonDup pool; requireNonDup receipt; requireNonDup owner; requireNonDup dex; requireNonDup mkt
  requireNonDup destTok; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkInsPool pool progId

  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (pData + InsPoolOff.dex))            IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (pData + InsPoolOff.market))         IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint)     (pData + InsPoolOff.quoteMint))      IErr.mintMismatch

  -- Validate `InsReceipt` ownership & pool binding
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + InsRecOff.pool)  (AccountView.keyPtr pool))  IErr.poolMismatch
  SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

  let burnShares ← loadU64 ix.ptr 1
  SolanaM.require (burnShares > 0) PErr.invalidParams
  let curSh ← loadU64 rData InsRecOff.shares
  let totSh ← loadU64 pData InsPoolOff.totalShares
  SolanaM.require (curSh <= totSh) PErr.nonzeroState
  SolanaM.require (burnShares <= curSh) PErr.insufficientFunds
  SolanaM.require (totSh > 0) PErr.nonzeroState

  -- Enforce optional anti-JIT withdraw cooldown
  let cd ← loadU64 pData InsPoolOff.cooldownSlots
  if cd > 0 then
    let curSlot ← getClockSlot
    let depSlot := (← loadU32 rData InsRecOff.lastDepositBucket).toUInt64 <<< 4
    let unlockSlot ← checkedAdd64 depSlot cd
    SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive

  -- Read live unencumbered `I = mkt.insurance` BEFORE CPI!
  -- If `mkt` was already tombstoned & closed (0-byte System account), treat `I = 0` so
  -- LPs can ALWAYS burn worthless shares and reclaim `InsReceipt` rent!
  let ins ←
    if (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) &&
       (← AccountView.dataLen mkt) >= MktOff.size &&
       (← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET then
      loadU64 (AccountView.dataPtr mkt) MktOff.insurance
    else pure 0

  -- Cash-only pro-rata payout (`payout <= ins` ALWAYS!)
  let payout ← mulDiv64 burnShares ins totSh

  -- Checks-Effects-Interactions: burn shares BEFORE PDA-signed CPI!
  let newRecSh := curSh - burnShares
  let newTotSh := totSh - burnShares
  storeU64 rData InsRecOff.shares newRecSh
  storeU64 pData InsPoolOff.totalShares newTotSh

  if payout > 0 then
    SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
    checkTokenProg tokProg
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  mkt
    storeU64 accs7 16 pool
    storeU64 accs7 24 destTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 vaultPda
    storeU64 accs7 48 tokProg
    let bump ← loadU8 pData InsPoolOff.bump
    cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) bump
  log64 EVT_INS_WITHDRAW burnShares payout newTotSh ins

/-- Op 3 (`CloseReceipt`): Permanently close an empty (`shares == 0`) `InsReceipt`,
    zeroing all bytes, stamping `MAGIC_CLOSED` ("DEAD"), and refunding 100% rent to `owner`.
    Accounts (2): `0. receipt (W)`, `1. owner (W, S)`.
    Ix data (1 byte): `[3]`. -/
def handleCloseReceipt (input : Ptr) : SolanaM Unit := do
  let (receipt, owner, _, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch
  SolanaM.require ((← loadU64 rData InsRecOff.shares) == 0) IErr.sharesNonzero

  zeroWords rData 0 (InsRecOff.size >>> 3)
  storeU32 rData InsRecOff.magic MAGIC_CLOSED
  let recLam ← AccountView.lamports receipt
  let ownLam ← AccountView.lamports owner
  AccountView.setLamports owner (← checkedAdd64 ownLam recLam)
  AccountView.setLamports receipt 0
  log64 EVT_INS_CLOSE recLam 0 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitPool input
  else if op == 1 then handleDeposit input
  else if op == 2 then handleWithdraw input
  else if op == 3 then handleCloseReceipt input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.InsuranceModule
