import Percolator.Insurance.Audit.Insurance

/-!
# Percolator.Insurance.Audit.InsuranceCpi

Half 2 user-facing audit promises directly over REAL compiled `Percolator.InsuranceModule.dispatch`
(`executeChainTxnWithCpi` / Agave `.committed` linked-callee mode `runInsCpiL`), plus one concrete
outer-existential (`∃`) non-vacuity witness per promise.
Zero cross-program `Percolator.Core` import in `Percolator/Insurance/Audit/` (the cross-program
bridge instantiating `CoreAccepts`, `CpiNoForgePid`, `WithdrawLive`, `DelayedExitLive`, and
`DelayedExitLiveRealCoreNV` with REAL `Percolator.Core.dispatch` lives in `CrossAudit.lean`).
-/
namespace Percolator.Insurance.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule

/-! ### Real Deployed Dispatcher & Core-Decoupled Conditional CPI Contract -/

abbrev runInsCpi (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpi : VerifyCpiHandler) : Chain :=
  executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix cpi

abbrev insCpiOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpi : VerifyCpiHandler) : Bool :=
  Contract.succeeded (Percolator.InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi))

/-- Agave linked-callee runner (`linkedCalleeProgs := linked`, enabling `.committed` writeback for
    nested Core -> SPL Token v1 CPIs, and equal to `runInsCpi` when `linked = []`). -/
abbrev runInsCpiL (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : Chain :=
  match Percolator.InsuranceModule.dispatch ACC_MEM_LO
      { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked } with
  | .ok () sPost => commitTx c ms sg sPost
  | .err _ _ => c

abbrev insCpiOkL (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : Bool :=
  Contract.succeeded (Percolator.InsuranceModule.dispatch ACC_MEM_LO
    { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked })

def depositCoreCheckCpi (corePid : Pubkey) (amount : UInt64) : VerifyCpiHandler := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr == corePid && inv.dataLen == 9 &&
      mem inv.dataPtr == IxOp.depositInsurance && memReadU64 mem (inv.dataPtr + 1) == amount
  then (0, mem) else (1, mem)

def withdrawCoreCheckCpi (corePid : Pubkey) (op : UInt8) (payout : UInt64) : VerifyCpiHandler := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr == corePid && inv.dataLen == 9 && mem inv.dataPtr == op &&
      memReadU64 mem (inv.dataPtr + 1) == payout && inv.infos.length == 7 && inv.metasLen == 7
  then (0, mem) else (1, mem)

/-- Agave non-duplicate slot geometry for `info` + pairwise disjoint slots & stack `SolAccountInfo`s. -/
def CpiSlotLayout (mem : UInt64 → UInt8) (info : CpiAccountInfo) : Prop :=
  let s := info.keyPtr - 8
  ACC_MEM_LO.toNat + 8 ≤ s.toNat ∧ s.toNat + 88 + info.dataLen.toNat < 2 ^ 64 ∧
  mem s = ABI.nonDupMarker ∧ info.keyPtr = s + 8 ∧ info.ownerPtr = s + 40 ∧
  info.lamportsPtr = s + 72 ∧ info.dataPtr = s + 88 ∧ info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat

def CpiInfosClean (mem : UInt64 → UInt8) (infos : List CpiAccountInfo) : Prop :=
  (∀ a ∈ infos, CpiSlotLayout mem a) ∧
  ∀ i j : Fin infos.length, i ≠ j →
    ((infos[i].keyPtr - 8).toNat + 88 + infos[i].dataLen.toNat ≤ (infos[j].keyPtr - 8).toNat ∨
     (infos[j].keyPtr - 8).toNat + 88 + infos[j].dataLen.toNat ≤ (infos[i].keyPtr - 8).toNat) ∧
    (infos[i].infoPtr.toNat + 56 ≤ infos[j].infoPtr.toNat ∨
     infos[j].infoPtr.toNat + 56 ≤ infos[i].infoPtr.toNat)

/-- `info` in caller memory `mem` faithfully represents `ChainAcct` `a` at `key`. -/
def CpiInfoMatches (mem : UInt64 → UInt8) (info : CpiAccountInfo) (key : Pubkey) (a : ChainAcct) : Prop :=
  memReadPubkey mem info.keyPtr = key ∧ memReadPubkey mem info.ownerPtr = a.owner ∧
  mem (info.keyPtr - 8 + 3) = (if a.executable then 1 else 0) ∧
  memReadU64 mem info.lamportsPtr = a.lamports ∧ info.dataLen = UInt64.ofNat a.data.size ∧
  memReadU64 mem (info.infoPtr + 16) = info.dataLen ∧ memReadU64 mem (info.lamportsPtr + 8) = info.dataLen ∧
  ∀ i, i < a.data.size → mem (info.dataPtr + UInt64.ofNat i) = byteArrayRead a.data i

/-- Pre-state on-chain conditions checked by real Core Op 9 (`withdrawInsurance`) / Op 25
    (`withdrawBuffer`) and classic SPL Token v1 before debiting `(dex, mkt, vault)` and crediting `dest`. -/
def CoreWithdrawPre (c : Chain) (pool dex mkt dest mint vault core : Pubkey) (payout : UInt64) : Prop :=
  let p := InsPoolView.readBytes (c.acctOrEmpty pool).data
  let d := Dex.readBytes (c.acctOrEmpty dex).data
  let m := Market.readBytes (c.acctOrEmpty mkt).data
  pool ≠ Pubkey.zero ∧ (c.acctOrEmpty dex).owner = core ∧ (c.acctOrEmpty dex).data.size = Dex.size.toNat ∧
  d.magic = MAGIC_DEX ∧ d.quoteMint = mint ∧ d.vaultPda = vault ∧
  payout ≤ (if p.kind == 0 then d.totalInsurance else d.totalBuffer) ∧ payout ≤ d.vaultBalance ∧
  (c.acctOrEmpty mkt).owner = core ∧ (c.acctOrEmpty mkt).data.size = Market.size.toNat ∧
  m.magic = MAGIC_MARKET ∧ m.dex = dex ∧ (if p.kind == 0 then m.insuranceAuth else m.bufferAuth) = pool ∧
  payout ≤ (if p.kind == 0 then m.insurance else m.buffer) ∧
  SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault payout d.decimals ∧
  pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dex d.vaultBump) (pubkeyToBytes core) = pubkeyToBytes vault ∧
  ConcreteIsOffCurvePda vault

abbrev CoreWithdrawMetasOk (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (dex mkt pool dest mint vault : Pubkey) : Prop :=
  inv.metasLen = 7 ∧
  (decodeCpiMetas mem inv.metasPtr 7).map (fun m => (memReadPubkey mem m.pubkeyPtr, m.isWritable, m.isSigner)) =
    [(dex, true, false), (mkt, true, false), (pool, false, true), (dest, true, false),
     (mint, false, false), (vault, true, false), (splTokenProgId, false, false)]

abbrev CpiBalOk (mem : UInt64 → UInt8) (i : CpiAccountInfo) (off sz lam bal : UInt64) : Prop :=
  memReadU64 mem (i.dataPtr + off) = bal ∧ memReadU64 mem (i.infoPtr + 16) = sz ∧
  memReadU64 mem (i.lamportsPtr + 8) = sz ∧ memReadU64 mem i.lamportsPtr = lam

/-- Conditional Core payout callee contract (`CoreAccepts`): given any valid 7-account Core Op 9 /
    Op 25 invocation on a chain `c` satisfying `CoreWithdrawPre` with `0 < payout` and clean Agave
    slots `[dex, mkt, pool, dest, mint, vault, splTokenProgId]` matching `c`, `cpi mem inv` succeeds
    (`rc = 0`), respects Agave data-length/writeback checks, debits `payout` from `mkt`, `dex`, and
    `vault`, and credits `dest.splAmount` by exact `+payout`.
    Satisfied by REAL `Percolator.Core.dispatch` (`CrossAudit.RealCoreSatisfiesWithdrawContract`)! -/
def CoreAccepts (c : Chain) (pid pool dex mkt dest mint vault core : Pubkey)
    (payout : UInt64) (cpi : VerifyCpiHandler) : Prop :=
  let kind := (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind
  let cashOff := if kind == 0 then MktOff.insurance else MktOff.buffer
  let totOff := if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer
  0 < payout → CoreWithdrawPre c pool dex mkt dest mint vault core payout →
  ∀ mem inv iDex iMkt iPool iDest iMint iVault iTok,
    let infos := [iDex, iMkt, iPool, iDest, iMint, iVault, iTok]
    inv.infos = infos → CoreWithdrawMetasOk mem inv dex mkt pool dest mint vault →
    [dex, mkt, pool, dest, mint, vault, splTokenProgId].Nodup → CpiInfosClean mem infos →
    memReadPubkey mem inv.progKeyPtr = core → inv.dataLen = 9 →
    mem inv.dataPtr = poolWithdrawOp kind → memReadU64 mem (inv.dataPtr + 1) = payout →
    cpiPrivilegesValid mem inv = true → cpiDataLensValid mem mem inv (cpiActiveInfos mem inv) = true →
    inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC →
    ([iDex, iMkt, iDest, iVault].all (cpiMetaAllowsWrite mem inv) = true ∧ cpiCalleeIsSigner mem inv 2 iPool = true) →
    CpiInfoMatches mem iDex dex (c.acctOrEmpty dex) → CpiInfoMatches mem iMkt mkt (c.acctOrEmpty mkt) →
    (memReadPubkey mem iPool.keyPtr = pool ∧ memReadPubkey mem iPool.ownerPtr = pid ∧
      iPool.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧ memReadU64 mem (iPool.infoPtr + 16) = iPool.dataLen ∧
      memReadU64 mem (iPool.lamportsPtr + 8) = iPool.dataLen) →
    CpiInfoMatches mem iDest dest (c.acctOrEmpty dest) → CpiInfoMatches mem iMint mint (c.acctOrEmpty mint) →
    CpiInfoMatches mem iVault vault (c.acctOrEmpty vault) →
    CpiInfoMatches mem iTok splTokenProgId (c.acctOrEmpty splTokenProgId) → iTok.dataLen ≤ MAX_ACCOUNT_DATA_LEN →
    let res := cpi mem inv
    res.1 = 0 ∧ cpiDataLensValid mem res.2 inv (cpiActiveInfos mem inv) = true ∧
    cpiCommittedWritebackOk mem res.2 inv = true ∧
    cpiTotalDataIncrease mem res.2 inv (cpiActiveInfos mem inv) ≤ MAX_TX_DATA_ALLOC ∧
    CpiBalOk res.2 iDest 64 165 (c.acctOrEmpty dest).lamports ((c.acctOrEmpty dest).splAmount + payout) ∧
    CpiBalOk res.2 iVault 64 165 (c.acctOrEmpty vault).lamports ((c.acctOrEmpty vault).splAmount - payout) ∧
    CpiBalOk res.2 iMkt cashOff Market.size (c.acctOrEmpty mkt).lamports
      (byteArrayReadU64 (c.acctOrEmpty mkt).data cashOff.toNat - payout) ∧
    CpiBalOk res.2 iDex totOff Dex.size (c.acctOrEmpty dex).lamports
      (byteArrayReadU64 (c.acctOrEmpty dex).data totOff.toNat - payout) ∧
    memReadU64 res.2 (iDex.dataPtr + DexOff.vaultBalance) =
      (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - payout

/-- Compact pool/receipt validity abbrevs shared across `Deposit*`, `Withdraw*`, and `DelayedExitLive`. -/
abbrev PoolBound (c : Chain) (pid pool core dex mkt mint : Pubkey) : Prop :=
  let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
  (c.acctOrEmpty pool).owner = pid ∧ InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool).data.size ∧
  p0.magic = MAGIC_INS_POOL ∧ p0.core = core ∧ p0.dex = dex ∧ p0.market = mkt ∧ p0.quoteMint = mint

abbrev RecBound (c : Chain) (pid receipt pool owner : Pubkey) : Prop :=
  let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
  (c.acctOrEmpty receipt).owner = pid ∧ (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat ∧
  r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool ∧ r0.owner = owner

abbrev NonExec4 (c : Chain) (a b d e : Pubkey) : Prop :=
  (c.acctOrEmpty a).executable = false ∧ (c.acctOrEmpty b).executable = false ∧
  (c.acctOrEmpty d).executable = false ∧ (c.acctOrEmpty e).executable = false

def coreDepositMetas (dex mkt owner srcTok mint vault tok : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨owner, false⟩, ⟨srcTok, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨tok, false⟩]
def coreDepositIx (amount : UInt64) : ByteArray := ⟨#[IxOp.depositInsurance] ++ (u64ToLeBytes amount).toArray⟩

/-! ### Pure Pricing & Cash-Only Withdrawal Helpers -/

def insWithdrawCash (c : Chain) (poolKey mktKey : Pubkey) : UInt64 :=
  if insMktMatchesPool c poolKey mktKey then
    let m := Market.readBytes (c.acctOrEmpty mktKey).data
    if (InsPoolView.readBytes (c.acctOrEmpty poolKey).data).kind == 0 then m.insurance else m.buffer
  else 0

def insWithdrawPayout (c : Chain) (poolKey receiptKey mktKey : Pubkey) (burn : UInt64) : UInt64 :=
  let p := InsPoolView.readBytes (c.acctOrEmpty poolKey).data
  let r := InsReceiptView.readBytes (c.acctOrEmpty receiptKey).data
  let live := UInt64.ofNat (floorMulDivNat burn.toNat (insWithdrawCash c poolKey mktKey).toNat p.totalShares.toNat)
  let cap := if p.delay > 0 then UInt64.ofNat (floorMulDivNat burn.toNat r.exitCap.toNat r.pending.toNat)
    else 0xFFFFFFFFFFFFFFFF
  if live <= cap then live else cap

def withdrawnPool (burn : UInt64) (p : InsPoolView) : InsPoolView := { p with totalShares := p.totalShares - burn }

def withdrawnReceipt (p : InsPoolView) (burn : UInt64) (r : InsReceiptView) : InsReceiptView :=
  let newSh := r.shares - burn
  let newPend := if p.delay > 0 then r.pending - burn else r.pending
  let capLim := UInt64.ofNat (floorMulDivNat burn.toNat r.exitCap.toNat r.pending.toNat)
  { r with shares := newSh, pending := newPend
           minShares := if newSh == 0 then 0 else if r.minShares <= newSh then r.minShares else newSh
           requestSlot := if p.delay > 0 && newPend == 0 then 0 else r.requestSlot
           unlock := if p.delay > 0 && newPend == 0 then 0 else r.unlock
           exitCap := if p.delay > 0 then (if newPend == 0 then 0 else r.exitCap - capLim) else r.exitCap }

/-! ### Canonical Account Meta & Instruction Builders (Ops 1 & 2) -/

def depositMetas (pool receipt owner dex mkt srcTok mint vault tok core : Pubkey) : List TxAccMeta :=
  [⟨pool, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨dex, true⟩, ⟨mkt, true⟩,
   ⟨srcTok, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨tok, false⟩, ⟨core, false⟩]

def depositIx (amount : UInt64) : ByteArray := ⟨⟨[1] ++ u64ToLeBytes amount⟩⟩
def depositIxMin (a m : UInt64) : ByteArray := ⟨⟨[1] ++ u64ToLeBytes a ++ u64ToLeBytes m⟩⟩
def withdrawMetas (pool receipt owner dex mkt dest mint vault tok core : Pubkey) : List TxAccMeta :=
  depositMetas pool receipt owner dex mkt dest mint vault tok core
def withdrawIx (burn : UInt64) : ByteArray := ⟨⟨[2] ++ u64ToLeBytes burn⟩⟩
def withdrawIxMin (b m : UInt64) : ByteArray := ⟨⟨[2] ++ u64ToLeBytes b ++ u64ToLeBytes m⟩⟩
def withdrawIxMinPad (b m : UInt64) : ByteArray := ⟨⟨[2] ++ u64ToLeBytes b ++ u64ToLeBytes m ++ [0]⟩⟩

/-! ### Op 1 (`Deposit`): `#252` Zero-Dilution & Pricing Promises -/

def DepositZeroDilutionAndBooks : Prop :=
  ∀ c pid ms sg ix cpi,
    LocalTxSetup c ms sg ix pid → InsLive c ms → 0 < ix.size → byteArrayRead ix 0 = 1 →
    insCpiOk c pid ms sg ix cpi = true →
    ∃ pool receipt owner dex mkt srcTok mint vault tok core rest minted newTotSh p' r',
      ms = pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest ∧
      (ix.size = 9 ∨ 17 ≤ ix.size) ∧
      let amount := byteArrayReadU64 ix 1
      let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let nav := if p0.kind = 0 then m0.insurance else m0.buffer
      0 < amount ∧ owner.key ∈ sg ∧ PoolBound c pid pool.key core.key dex.key mkt.key mint.key ∧
      (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧ (c.acctOrEmpty mkt.key).owner = core.key ∧
      Market.size.toNat ≤ (c.acctOrEmpty mkt.key).data.size ∧ m0.magic = MAGIC_MARKET ∧
      m0.marketId = p0.marketId ∧ m0.status = STATUS_ACTIVE ∧ (p0.kind = 0 → m0.insFronted = 0) ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧ (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat ∧
      (r0.magic = 0 → receipt.key ∈ sg) ∧
      (r0.magic ≠ 0 → r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool.key ∧ r0.owner = owner.key) ∧
      (17 ≤ ix.size → byteArrayReadU64 ix 9 ≤ minted) ∧
      ((p0.totalShares = 0 ∧ DEAD_INS_SHARES < amount ∧ minted = amount - DEAD_INS_SHARES ∧
          nav.toNat + amount.toNat < 2 ^ 64 ∧ newTotSh = nav + amount) ∨
        (0 < p0.totalShares ∧ 0 < nav ∧ 0 < minted ∧
          minted.toNat = floorMulDivNat amount.toNat p0.totalShares.toNat nav.toNat ∧
          p0.totalShares.toNat + minted.toNat < 2 ^ 64 ∧ newTotSh = p0.totalShares + minted ∧
          minted.toNat * nav.toNat ≤ amount.toNat * p0.totalShares.toNat ∧
          (p0.kind = 0 →
            let cashOut := floorMulDivNat minted.toNat (m0.insurance.toNat + amount.toNat) newTotSh.toNat
            cashOut ≤ amount.toNat ∧
            amount.toNat * newTotSh.toNat < (cashOut + 1) * newTotSh.toNat + m0.insurance.toNat ∧
            (m0.insurance.toNat ≤ newTotSh.toNat → amount.toNat ≤ cashOut + 1)))) ∧
      (runInsCpi c pid ms sg ix cpi).accts pool.key = some p' ∧
      (runInsCpi c pid ms sg ix cpi).accts receipt.key = some r' ∧
      (InsPoolView.readBytes p'.data).totalShares = newTotSh ∧
      (InsReceiptView.readBytes r'.data).shares = (if r0.magic = 0 then 0 else r0.shares) + minted

def DepositRejectsFrontedOrBadAuth : Prop :=
  ∀ c pid pool receipt owner dex mkt srcTok mint vault tok core rest sg ix cpi,
    let ms := pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 1 →
    (owner.key ∉ sg ∨ (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0) ∨
      (p0.kind = 0 ∧ m0.insFronted ≠ 0) ∨ m0.status ≠ STATUS_ACTIVE ∨
      (r0.magic = 0 ∧ receipt.key ∉ sg)) →
    insCpiOk c pid ms sg ix cpi = false ∧ (runInsCpi c pid ms sg ix cpi).accts = c.accts

/-! ### Op 2 (`Withdraw`): Cash-Only Exit, Paying Liveness (`WdLive`) & 2-Tx `Exit` -/

def WithdrawCashOnlyAndBounds : Prop :=
  ∀ c pid ms sg ix cpi,
    LocalTxSetup c ms sg ix pid → InsLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 2 → insCpiOk c pid ms sg ix cpi = true →
    ∃ pool receipt owner dex mkt dest mint vault tok core rest p' r',
      ms = pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest ∧
      (ix.size = 9 ∨ 17 ≤ ix.size) ∧
      let burn := byteArrayReadU64 ix 1
      let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let cash := insWithdrawCash c pool.key mkt.key
      let payout := insWithdrawPayout c pool.key receipt.key mkt.key burn
      owner.key ∈ sg ∧ PoolBound c pid pool.key core.key dex.key mkt.key mint.key ∧
      RecBound c pid receipt.key pool.key owner.key ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ p0.totalShares ∧
      (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) ∧
      (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) ∧
      payout.toNat ≤ floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat ∧ payout ≤ cash ∧
      (p0.delay = 0 → payout.toNat = floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat) ∧
      (17 ≤ ix.size → byteArrayReadU64 ix 9 ≤ payout) ∧
      cash.toNat * (p0.totalShares.toNat - burn.toNat) ≤ (cash.toNat - payout.toNat) * p0.totalShares.toNat ∧
      (runInsCpi c pid ms sg ix cpi).accts pool.key = some p' ∧
      (runInsCpi c pid ms sg ix cpi).accts receipt.key = some r' ∧
      InsPoolView.readBytes p'.data = withdrawnPool burn p0 ∧
      InsReceiptView.readBytes r'.data = withdrawnReceipt p0 burn r0 ∧
      (payout = 0 → ∀ k, k ≠ pool.key → k ≠ receipt.key → (runInsCpi c pid ms sg ix cpi).accts k = c.accts k)

abbrev WithdrawPayPre (c : Chain) (pid pool dex mkt dest mint vault tok core : Pubkey)
    (payout : UInt64) (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : Prop :=
  let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
  tok = splTokenProgId ∧ NonExec4 c dex mkt dest vault ∧
  pdaDerive (insPoolSeedBytes p0.kind mkt p0.cooldown p0.delay p0.bump) (pubkeyToBytes pid) =
    pubkeyToBytes pool ∧ ConcreteIsOffCurvePda pool ∧ pubkeyToBytes core ∈ linked ∧
  CoreWithdrawPre c pool dex mkt dest mint vault core payout ∧
  CoreAccepts c pid pool dex mkt dest mint vault core payout cpi

abbrev WithdrawSettled (c cPost : Chain) (pool receipt dex mkt dest vault : Pubkey)
    (payout : UInt64) (pExp : InsPoolView) (rExp : InsReceiptView) : Prop :=
  let kind := (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind
  let cashOff := if kind == 0 then MktOff.insurance else MktOff.buffer
  let totOff := if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer
  (∃ p' r', cPost.accts pool = some p' ∧ cPost.accts receipt = some r' ∧
    InsPoolView.readBytes p'.data = pExp ∧ InsReceiptView.readBytes r'.data = rExp) ∧
  (0 < payout →
    ∃ m' d' v' dst', cPost.accts mkt = some m' ∧ cPost.accts dex = some d' ∧
      cPost.accts vault = some v' ∧ cPost.accts dest = some dst' ∧
      dst'.splAmount = (c.acctOrEmpty dest).splAmount + payout ∧
      v'.splAmount = (c.acctOrEmpty vault).splAmount - payout ∧
      byteArrayReadU64 m'.data cashOff.toNat = byteArrayReadU64 (c.acctOrEmpty mkt).data cashOff.toNat - payout ∧
      byteArrayReadU64 d'.data totOff.toNat = byteArrayReadU64 (c.acctOrEmpty dex).data totOff.toNat - payout ∧
      (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - payout)

def WithdrawLive : Prop :=
  ∀ c pid pool receipt owner dex mkt dest mint vault tok core burn cpi linked,
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault tok core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let payout := insWithdrawPayout c pool receipt mkt burn
    LocalTxSetup c ms [owner] (withdrawIx burn) pid → InsLive c ms →
    PoolBound c pid pool core dex mkt mint → RecBound c pid receipt pool owner →
    0 < burn → burn ≤ r0.shares → r0.shares ≤ p0.totalShares →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) →
    (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) →
    (0 < payout → WithdrawPayPre c pid pool dex mkt dest mint vault tok core payout cpi linked) →
    insCpiOkL c pid ms [owner] (withdrawIx burn) cpi linked = true ∧
    WithdrawSettled c (runInsCpiL c pid ms [owner] (withdrawIx burn) cpi linked) pool receipt dex mkt dest vault
      payout (withdrawnPool burn p0) (withdrawnReceipt p0 burn r0)

def DelayedExitLive : Prop :=
  ∀ c pid pool receipt owner dex mkt dest mint vault tok core req slot2 cpi linked,
    let reqMs := requestWithdrawMetas pool receipt owner mkt
    let wdMs := withdrawMetas pool receipt owner dex mkt dest mint vault tok core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    LocalTxSetup c reqMs [owner] (requestWithdrawIx req) pid → InsLive c reqMs →
    LocalTxSetup c wdMs [owner] (withdrawIx req) pid → InsLive c wdMs →
    PoolBound c pid pool core dex mkt mint → RecBound c pid receipt pool owner →
    0 < p0.delay → r0.pending = 0 → 0 < req → req ≤ r0.shares → r0.shares ≤ p0.totalShares →
    floorMulDivNat req.toNat (insPoolNav c pool mkt).toNat p0.totalShares.toNat < 2 ^ 64 →
    c.slot.toNat + p0.delay.toNat < 2 ^ 64 → c.slot + p0.delay ≤ slot2 →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ slot2.toNat) →
    let c2 := { runIns c pid reqMs [owner] (requestWithdrawIx req) with slot := slot2 }
    let payout := insWithdrawPayout c2 pool receipt mkt req
    (0 < payout → WithdrawPayPre c2 pid pool dex mkt dest mint vault tok core payout cpi linked) →
    insOk c pid reqMs [owner] (requestWithdrawIx req) = true ∧
    insCpiOkL c2 pid wdMs [owner] (withdrawIx req) cpi linked = true ∧
    WithdrawSettled c2 (runInsCpiL c2 pid wdMs [owner] (withdrawIx req) cpi linked) pool receipt dex mkt dest
      vault payout (withdrawnPool req p0) (withdrawnReceipt p0 req (requestedReceipt c pool mkt req r0))

def WithdrawRejectsInvalidCall : Prop :=
  ∀ c pid pool receipt owner dex mkt dest mint vault tok core rest sg ix cpi,
    let ms := pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
    let burn := byteArrayReadU64 ix 1
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 2 →
    (owner.key ∉ sg ∨ r0.owner ≠ owner.key ∨ p0.totalShares < r0.shares ∨ (ix.size ≠ 9 ∧ ix.size < 17) ∨
      (9 ≤ ix.size ∧ (burn = 0 ∨ r0.shares < burn)) ∨
      (17 ≤ ix.size ∧ insWithdrawPayout c pool.key receipt.key mkt.key burn < byteArrayReadU64 ix 9) ∨
      (0 < p0.cooldown ∧ c.slot.toNat < r0.depositSlot.toNat + p0.cooldown.toNat) ∨
      (0 < p0.delay ∧ (r0.pending = 0 ∨ (9 ≤ ix.size ∧ r0.pending < burn) ∨ c.slot < r0.unlock))) →
    insCpiOk c pid ms sg ix cpi = false ∧ (runInsCpi c pid ms sg ix cpi).accts = c.accts

def DispatchRejectsUnknownOpcode : Prop :=
  ∀ c pid ms sg ix cpi,
    LocalTxSetup c ms sg ix pid → (ix.size = 0 ∨ 6 ≤ byteArrayRead ix 0) →
    insCpiOk c pid ms sg ix cpi = false ∧ (runInsCpi c pid ms sg ix cpi).accts = c.accts

/-! ### Program-Owned Typing Genesis (`CoreDistinctFromPid`), Share Ledger & Owner Frame -/

def isInsReceipt (c : Chain) (pid poolKey k : Pubkey) : Bool :=
  match c.accts k with
  | none => false
  | some a =>
    a.owner == pid && a.data.size == InsRecOff.size.toNat &&
    (InsReceiptView.readBytes a.data).magic == MAGIC_INS_RECPT &&
    (InsReceiptView.readBytes a.data).pool == poolKey

def receiptSharesOf (c : Chain) (pid poolKey k : Pubkey) : Nat :=
  if isInsReceipt c pid poolKey k then (InsReceiptView.readBytes (c.acctOrEmpty k).data).shares.toNat else 0

def liveReceiptSum (c : Chain) (pid poolKey : Pubkey) (keys : List Pubkey) : Nat :=
  keys.foldl (fun acc k => acc + receiptSharesOf c pid poolKey k) 0

def ShareLedgerInv (c : Chain) (pid poolKey : Pubkey) (keys : List Pubkey) : Prop :=
  keys.Nodup ∧ (∀ k, isInsReceipt c pid poolKey k = true → k ∈ keys) ∧
  liveReceiptSum c pid poolKey keys ≤ (InsPoolView.readBytes (c.acctOrEmpty poolKey).data).totalShares.toNat

def CoreDistinctFromPid (c : Chain) (pid : Pubkey) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = pid → InsPoolOff.size.toNat ≤ a.data.size →
    (InsPoolView.readBytes a.data).magic = MAGIC_INS_POOL → (InsPoolView.readBytes a.data).core ≠ pid

def InsOwnedTyped (c : Chain) (pid : Pubkey) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = pid →
    (InsPoolOff.size.toNat ≤ a.data.size ∧ (InsPoolView.readBytes a.data).magic = MAGIC_INS_POOL ∧
      (InsPoolView.readBytes a.data).core ≠ pid) ∨
    (a.data.size = InsRecOff.size.toNat ∧
      ((InsReceiptView.readBytes a.data).magic = 0 ∨ (InsReceiptView.readBytes a.data).magic = MAGIC_INS_RECPT))

/-- Ownership-respecting CPI callee premise for 9-byte Core liquidity CPIs (`Ops 8/9/24/25`),
    satisfied by REAL `Percolator.Core.dispatch` (`CrossAudit.RealCoreNoForgePid`)! -/
def CpiNoForgePid (pid : Pubkey) (cpi : VerifyCpiHandler) : Prop :=
  ∀ mem inv info, memReadPubkey mem inv.progKeyPtr ≠ pid → inv.dataLen = 9 →
    (mem inv.dataPtr = IxOp.depositInsurance ∨ mem inv.dataPtr = IxOp.withdrawInsurance ∨
     mem inv.dataPtr = IxOp.depositBuffer ∨ mem inv.dataPtr = IxOp.withdrawBuffer) →
    CpiInfosClean mem inv.infos → cpiPrivilegesValid mem inv = true → (cpi mem inv).1 = 0 →
    info ∈ cpiActiveInfos mem inv → memReadPubkey mem info.ownerPtr ≠ pid →
    memReadPubkey (cpi mem inv).2 info.ownerPtr ≠ pid

def InsOwnedTypedGenesis : Prop :=
  (∀ c pid, (∀ k a, c.accts k = some a → a.owner ≠ pid) → InsOwnedTyped c pid) ∧
  (∀ c pid, InsOwnedTyped c pid → CoreDistinctFromPid c pid) ∧
  (∀ c pid ms sg ix cpi, LocalTxSetup c ms sg ix pid → InsLive c ms → pid ≠ Pubkey.zero →
    (0 < ix.size → byteArrayRead ix 0 ≠ 0 → CpiNoForgePid pid cpi) →
    (0 < ix.size → byteArrayRead ix 0 = 0 → cpi = defaultCpiHandler) →
    InsOwnedTyped c pid → InsOwnedTyped (runInsCpi c pid ms sg ix cpi) pid)

abbrev TargetPoolLive (c : Chain) (pid targetPool : Pubkey) : Prop :=
  ∃ p, c.accts targetPool = some p ∧ p.owner = pid ∧ InsPoolOff.size.toNat ≤ p.data.size ∧
    (InsPoolView.readBytes p.data).magic = MAGIC_INS_POOL

def ShareLedgerGenesis : Prop :=
  (∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → InsLive c ms → pid ≠ Pubkey.zero →
    0 < ix.size → byteArrayRead ix 0 = 0 → insOk c pid ms sg ix = true →
    ∃ pool rest, ms = pool :: rest ∧
      ((∀ k, isInsReceipt c pid pool.key k = false) → ShareLedgerInv (runIns c pid ms sg ix) pid pool.key [])) ∧
  (∀ c pid targetPool keys ms sg ix cpi, LocalTxSetup c ms sg ix pid → InsLive c ms → pid ≠ Pubkey.zero →
    CoreDistinctFromPid c pid → (0 < ix.size → byteArrayRead ix 0 ≠ 0 → CpiNoForgePid pid cpi) →
    (0 < ix.size → byteArrayRead ix 0 = 0 → cpi = defaultCpiHandler) →
    TargetPoolLive c pid targetPool → ShareLedgerInv c pid targetPool keys →
    ∃ keys', ShareLedgerInv (runInsCpi c pid ms sg ix cpi) pid targetPool keys')

def OwnerOnlyReceiptFrame : Prop :=
  ∀ c pid rKey rec ms sg ix cpi, LocalTxSetup c ms sg ix pid → InsLive c ms → pid ≠ Pubkey.zero →
    CoreDistinctFromPid c pid → (0 < ix.size → byteArrayRead ix 0 = 0 → cpi = defaultCpiHandler) →
    c.accts rKey = some rec → rec.owner = pid → rec.data.size = InsRecOff.size.toNat →
    (InsReceiptView.readBytes rec.data).magic = MAGIC_INS_RECPT →
    rec.lamports ≠ 0 → (InsReceiptView.readBytes rec.data).owner ∉ sg →
    ∃ rec', (runInsCpi c pid ms sg ix cpi).accts rKey = some rec' ∧ rec'.owner = pid ∧ rec'.data = rec.data

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (1-to-1 Paired) -/

def DepositZeroDilutionAndBooksNV : Prop :=
  ∃ c pid pool receipt owner dex mkt srcTok mint vault core amount p' r',
    let ms := depositMetas pool receipt owner dex mkt srcTok mint vault splTokenProgId core
    let ix := depositIx amount
    let cpi := depositCoreCheckCpi core amount
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    LocalTxSetup c ms [owner] ix pid ∧ InsLive c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧ 0 < amount ∧
    p0.kind = 0 ∧ (Market.readBytes (c.acctOrEmpty mkt).data).insFronted = 0 ∧ 0 < p0.totalShares ∧
    insCpiOk c pid ms [owner] ix cpi = true ∧
    (runInsCpi c pid ms [owner] ix cpi).accts pool = some p' ∧
    (runInsCpi c pid ms [owner] ix cpi).accts receipt = some r' ∧
    0 < (InsPoolView.readBytes p'.data).totalShares - p0.totalShares ∧
    (InsReceiptView.readBytes r'.data).shares =
      (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares +
        ((InsPoolView.readBytes p'.data).totalShares - p0.totalShares)

def DepositRejectsFrontedOrBadAuthNV : Prop :=
  ∃ cFronted cZero pid pool receipt owner dex mkt srcTok mint vault core amount,
    let ms := depositMetas pool receipt owner dex mkt srcTok mint vault splTokenProgId core
    let ix := depositIx amount
    let cpi := depositCoreCheckCpi core amount
    LocalTxSetup cFronted ms [owner] ix pid ∧ LocalTxSetup cZero ms [owner] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧ 0 < amount ∧
    (InsPoolView.readBytes (cFronted.acctOrEmpty pool).data).kind = 0 ∧
    0 < (Market.readBytes (cFronted.acctOrEmpty mkt).data).insFronted ∧
    (Market.readBytes (cZero.acctOrEmpty mkt).data).insFronted = 0 ∧
    insCpiOk cFronted pid ms [owner] ix cpi = false ∧
    (runInsCpi cFronted pid ms [owner] ix cpi).accts = cFronted.accts ∧
    insCpiOk cZero pid ms [owner] ix cpi = true

def WithdrawCashOnlyAndBoundsNV : Prop :=
  ∃ c pid pool receipt owner dex mkt dest mint vault core burn p' r',
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let ix := withdrawIx burn
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let pay := insWithdrawPayout c pool receipt mkt burn
    let cpi := withdrawCoreCheckCpi core (poolWithdrawOp p0.kind) pay
    LocalTxSetup c ms [owner] ix pid ∧ InsLive c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ 0 < burn ∧
    0 < pay ∧ 0 < (Market.readBytes (c.acctOrEmpty mkt).data).insFronted ∧ insCpiOk c pid ms [owner] ix cpi = true ∧
    (runInsCpi c pid ms [owner] ix cpi).accts pool = some p' ∧
    (runInsCpi c pid ms [owner] ix cpi).accts receipt = some r' ∧
    InsPoolView.readBytes p'.data = withdrawnPool burn p0 ∧
    InsReceiptView.readBytes r'.data = withdrawnReceipt p0 burn (InsReceiptView.readBytes (c.acctOrEmpty receipt).data)

def WithdrawRejectsInvalidCallNV : Prop :=
  ∃ c pid pool receipt owner dex mkt dest mint vault core burn minPay,
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let ix := withdrawIx burn
    let ixPad := withdrawIxMinPad burn minPay
    let pay := insWithdrawPayout c pool receipt mkt burn
    let cpi := withdrawCoreCheckCpi core (poolWithdrawOp (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind) pay
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [owner] ix pid ∧ LocalTxSetup c ms [owner] ixPad pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ ixPad.size = 18 ∧ byteArrayRead ixPad 0 = 2 ∧
    0 < burn ∧ 0 < pay ∧ pay < minPay ∧
    insCpiOk c pid ms [] ix cpi = false ∧ (runInsCpi c pid ms [] ix cpi).accts = c.accts ∧
    insCpiOk c pid ms [owner] ixPad cpi = false ∧ (runInsCpi c pid ms [owner] ixPad cpi).accts = c.accts ∧
    insCpiOk c pid ms [owner] ix cpi = true

def WithdrawLiveNV : Prop :=
  ∃ c pid pool receipt owner dex mkt dest mint vault core burn cpi linked,
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let ix := withdrawIx burn
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let pay := insWithdrawPayout c pool receipt mkt burn
    LocalTxSetup c ms [owner] ix pid ∧ InsLive c ms ∧
    PoolBound c pid pool core dex mkt mint ∧ RecBound c pid receipt pool owner ∧
    p0.delay = 0 ∧ 0 < (Market.readBytes (c.acctOrEmpty mkt).data).insFronted ∧ 0 < burn ∧ 0 < pay ∧
    WithdrawPayPre c pid pool dex mkt dest mint vault splTokenProgId core pay cpi linked ∧
    insCpiOkL c pid ms [owner] ix cpi linked = true ∧
    WithdrawSettled c (runInsCpiL c pid ms [owner] ix cpi linked) pool receipt dex mkt dest vault pay
      (withdrawnPool burn p0) (withdrawnReceipt p0 burn (InsReceiptView.readBytes (c.acctOrEmpty receipt).data))

def DelayedExitLiveNV : Prop :=
  ∃ c pid pool receipt owner dex mkt dest mint vault core req slot2 cpi linked,
    let reqMs := requestWithdrawMetas pool receipt owner mkt
    let wdMs := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let c2 := { runIns c pid reqMs [owner] (requestWithdrawIx req) with slot := slot2 }
    let pay := insWithdrawPayout c2 pool receipt mkt req
    LocalTxSetup c reqMs [owner] (requestWithdrawIx req) pid ∧ InsLive c reqMs ∧
    LocalTxSetup c wdMs [owner] (withdrawIx req) pid ∧ InsLive c wdMs ∧
    0 < p0.delay ∧ r0.pending = 0 ∧ 0 < req ∧ c.slot + p0.delay ≤ slot2 ∧ 0 < pay ∧
    WithdrawPayPre c2 pid pool dex mkt dest mint vault splTokenProgId core pay cpi linked ∧
    insOk c pid reqMs [owner] (requestWithdrawIx req) = true ∧
    insCpiOkL c2 pid wdMs [owner] (withdrawIx req) cpi linked = true ∧
    WithdrawSettled c2 (runInsCpiL c2 pid wdMs [owner] (withdrawIx req) cpi linked) pool receipt dex mkt dest
      vault pay (withdrawnPool req p0) (withdrawnReceipt p0 req (requestedReceipt c pool mkt req r0))

def InsOwnedTypedGenesisNV : Prop :=
  ∃ c pid ms sg ix, LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧ 0 < ix.size ∧
    byteArrayRead ix 0 = 0 ∧ (∀ k a, c.accts k = some a → a.owner ≠ pid) ∧ insOk c pid ms sg ix = true ∧
    InsOwnedTyped (runIns c pid ms sg ix) pid ∧ CoreDistinctFromPid (runIns c pid ms sg ix) pid

def ShareLedgerGenesisNV : Prop :=
  (∃ c pid ms sg ix pool rest, LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧ 0 < ix.size ∧
    byteArrayRead ix 0 = 0 ∧ insOk c pid ms sg ix = true ∧ ms = pool :: rest ∧
    (∀ k, isInsReceipt c pid pool.key k = false) ∧ ShareLedgerInv (runIns c pid ms sg ix) pid pool.key []) ∧
  (∃ c pid targetPool keys keys' ms sg ix, LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧
    CoreDistinctFromPid c pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    insCpiOk c pid ms sg ix defaultCpiHandler = true ∧ TargetPoolLive c pid targetPool ∧
    ShareLedgerInv c pid targetPool keys ∧
    ShareLedgerInv (runInsCpi c pid ms sg ix defaultCpiHandler) pid targetPool keys') ∧
  (∃ c pid targetPool keys keys' ms sg ix cpi, LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧
    CoreDistinctFromPid c pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ CpiNoForgePid pid cpi ∧
    insCpiOk c pid ms sg ix cpi = true ∧ TargetPoolLive c pid targetPool ∧ ShareLedgerInv c pid targetPool keys ∧
    ShareLedgerInv (runInsCpi c pid ms sg ix cpi) pid targetPool keys')

def OwnerOnlyReceiptFrameNV : Prop :=
  ∃ c pid rKey rec rec' ms sg ix cpi, LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧
    CoreDistinctFromPid c pid ∧ (0 < ix.size → byteArrayRead ix 0 = 0 → cpi = defaultCpiHandler) ∧
    insCpiOk c pid ms sg ix cpi = true ∧ c.accts rKey = some rec ∧ rec.owner = pid ∧
    rec.data.size = InsRecOff.size.toNat ∧ (InsReceiptView.readBytes rec.data).magic = MAGIC_INS_RECPT ∧
    rec.lamports ≠ 0 ∧ (InsReceiptView.readBytes rec.data).owner ∉ sg ∧
    (runInsCpi c pid ms sg ix cpi).accts rKey = some rec' ∧ rec'.owner = pid ∧ rec'.data = rec.data

def DispatchRejectsUnknownOpcodeNV : Prop :=
  ∃ c pid pool receipt owner ix cpi,
    let ms := [⟨pool, false⟩, ⟨receipt, false⟩, ⟨owner, false⟩]
    LocalTxSetup c ms [owner] ix pid ∧ 0 < ix.size ∧ 6 ≤ byteArrayRead ix 0 ∧
    insCpiOk c pid ms [owner] ix cpi = false ∧ (runInsCpi c pid ms [owner] ix cpi).accts = c.accts

@[irreducible] def InsuranceCpiPromises : Prop :=
  DepositZeroDilutionAndBooks ∧ DepositRejectsFrontedOrBadAuth ∧ WithdrawCashOnlyAndBounds ∧
  WithdrawRejectsInvalidCall ∧ WithdrawLive ∧ DelayedExitLive ∧ DispatchRejectsUnknownOpcode ∧
  InsOwnedTypedGenesis ∧ ShareLedgerGenesis ∧ OwnerOnlyReceiptFrame ∧ DepositZeroDilutionAndBooksNV ∧
  DepositRejectsFrontedOrBadAuthNV ∧ WithdrawCashOnlyAndBoundsNV ∧ WithdrawRejectsInvalidCallNV ∧ WithdrawLiveNV ∧
  DelayedExitLiveNV ∧ DispatchRejectsUnknownOpcodeNV ∧ InsOwnedTypedGenesisNV ∧ ShareLedgerGenesisNV ∧
  OwnerOnlyReceiptFrameNV

end Percolator.Insurance.Audit
