import Percolator.Core.Audit.Withdraw
import Percolator.Core.Impl.SimpleOpsDsl
import Percolator.Core.Impl.AdminOpsDsl

/-!
# Percolator.Core.Audit.AdminAndOracle

User-facing promises and paired `*NV` witnesses directly over REAL compiled
`Percolator.Core.dispatch` for the SimpleOps lifecycle and oracle opcodes:
- Op 0 (`initDex`), Op 5 (`initPortfolio`), Op 4 (`updateOracle`),
  Op 2 (`createMarket`), Op 19 (`closeAccount`).
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl

def initDexMetas (dex admin mint vault tokProg sysProg : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨admin, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩, ⟨sysProg, false⟩]

def initDexIx (vaultBump decimals allowFreeze : UInt8) (rentLamports : UInt64) : ByteArray :=
  ⟨⟨[IxOp.initDex, vaultBump, decimals, allowFreeze] ++ u64ToLeBytes rentLamports⟩⟩

def initPortfolioMetas (dex pfl owner : Pubkey) : List TxAccMeta :=
  [⟨dex, false⟩, ⟨pfl, true⟩, ⟨owner, false⟩]

def initPortfolioIx : ByteArray := ⟨#[IxOp.initPortfolio]⟩

def updateOracleMetas (mkt oracleAuth : Pubkey) : List TxAccMeta := [⟨mkt, true⟩, ⟨oracleAuth, false⟩]

def updateOracleIx (newPrice : UInt64) (fundSign : UInt8) (fundE6 : UInt64) : ByteArray :=
  ⟨⟨[IxOp.updateOracle] ++ u64ToLeBytes newPrice ++ [fundSign] ++ u64ToLeBytes fundE6⟩⟩

def createMarketMetas (dex mkt mint oracleAuth : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨mint, false⟩, ⟨oracleAuth, false⟩]

def createMarketIx (initPrice imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi
    maxStaleness minMm : UInt64) : ByteArray :=
  ⟨⟨[IxOp.createMarket] ++ u64ToLeBytes initPrice ++ u64ToLeBytes imBps ++ u64ToLeBytes mmBps ++
    u64ToLeBytes liqFeeBps ++ u64ToLeBytes tradeFeeBps ++ u64ToLeBytes maxMoveBps ++
    u64ToLeBytes maxOi ++ List.replicate 8 0 ++ u64ToLeBytes maxStaleness ++ u64ToLeBytes minMm⟩⟩

def closeAccountMetas (acc authority dest : Pubkey) : List TxAccMeta :=
  [⟨acc, true⟩, ⟨authority, false⟩, ⟨dest, true⟩]

def closeAccountIx : ByteArray := ⟨#[IxOp.closeAccount]⟩

def oracleFundingCap (price cfg elapsed : UInt64) : Nat :=
  price.toNat * (((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min elapsed.toNat (SLOTS_PER_8H.toNat * 10)) /
    (POS_SCALE.toNat * SLOTS_PER_8H.toNat)

def oracleUpdateBudget (m0 : Market) (slot : UInt64) (ix : ByteArray) : Prop :=
  let price := byteArrayReadU64 ix 1
  let oldPrice := m0.markPrice
  let distance := if price ≥ oldPrice then price - oldPrice else oldPrice - price
  let limit := if slot == m0.lastOracleSlot + 1 && m0.maxMoveBps > 1 then m0.maxMoveBps >>> 1 else m0.maxMoveBps
  let sign := byteArrayRead ix 9
  let fund := byteArrayReadU64 ix 10
  let isEmpty := m0.oiLong = 0 ∧ m0.oiShort = 0 ∧ m0.rawBasisLong = 0 ∧ m0.rawBasisShort = 0
  (isEmpty ∧ sign = 0 ∧ fund = 0) ∨
  (¬ isEmpty ∧ distance.toNat + fund.toNat ≤ oldPrice.toNat * limit.toNat / BPS_DEN.toNat ∧
    ((m0.fundingCfg = 0 ∧ sign = 0 ∧ fund = 0) ∨
     (m0.fundingCfg ≠ 0 ∧ sign ≤ 1 ∧
      fund.toNat ≤ oracleFundingCap oldPrice m0.fundingCfg (slot - m0.lastOracleSlot))))

/-! ### Ops 0, 5, 4, 2, 19 Promises -/

def InitDexGenesisAndVault : Prop :=
  ∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.initDex → coreOk c pid ms sg ix = true →
    ∃ dex admin mint vault tokProg sysProg rest d0 d' v',
      ms = dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest ∧
      admin.key ∈ sg ∧ metaIsWritable ms dex.key = true ∧ metaIsWritable ms vault.key = true ∧
      c.accts dex.key = some d0 ∧ d0.owner = pid ∧ d0.data.size = Dex.size.toNat ∧ byteArrayReadU32 d0.data 0 = 0 ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧ d'.owner = pid ∧ d'.data.size = Dex.size.toNat ∧
      let b1 := Dex.readBytes d'.data
      b1.magic = MAGIC_DEX ∧ b1.quoteMint = mint.key ∧ b1.vaultPda = vault.key ∧
      b1.nextMarketId = 1 ∧ b1.nextPortfolioId = 0 ∧
      b1.vaultBalance = 0 ∧ b1.totalCapital = 0 ∧ b1.totalInsurance = 0 ∧
      b1.totalResidual = 0 ∧ b1.totalRewards = 0 ∧ b1.totalBuffer = 0 ∧ dexSolvent b1 ∧
      tokProg.key = splTokenProgId ∧ (runCore c pid ms sg ix).accts vault.key = some v' ∧
      v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧ 2_039_280 ≤ v'.lamports.toNat ∧
      v'.splMint = mint.key ∧ v'.splOwner = vault.key ∧
      v'.splState = 1 ∧ v'.splDelegateOpt = 0 ∧ v'.splCloseAuthOpt = 0 ∧
      (mint.key ≠ nativeMintPubkey → v'.splAmount = 0) ∧
      (∀ k, k ≠ dex.key → k ≠ admin.key → k ≠ vault.key →
        (c.accts k = none → metaIsWritable ms k = false) → (runCore c pid ms sg ix).accts k = c.accts k)

def InitDexRejectsAlreadyInitOrUnsigned : Prop :=
  ∀ c pid dex admin mint vault tokProg sysProg rest sg ix,
    let ms := dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.initDex →
    (byteArrayReadU32 (c.acctOrEmpty dex.key).data 0 ≠ 0 ∨ admin.key ∉ sg) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

def InitPortfolioFreshAndZeroLegs : Prop :=
  RefinesEv IxOp.initPortfolio initPortfolioHandler ∧
  ∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.initPortfolio → coreOk c pid ms sg ix = true →
    ∃ dex pfl owner rest p0 p', ms = dex :: pfl :: owner :: rest ∧
      owner.key ∈ sg ∧ c.accts pfl.key = some p0 ∧ p0.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 p0.data 0 = 0 ∧ (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      p'.owner = pid ∧ p'.data.size = PflOff.size.toNat ∧
      let z := ByteArray.empty
      PortfolioHeader.readBytes p'.data =
        { PortfolioHeader.readBytes z with magic := MAGIC_PORTFOLIO, dex := dex.key, owner := owner.key } ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → legAt p'.data j = Leg.readBytes z) ∧
      (∀ k, k ≠ pfl.key → (c.accts k = none → metaIsWritable ms k = false) →
        (runCore c pid ms sg ix).accts k = c.accts k)

def InitPortfolioRejectsUnsigned : Prop :=
  ∀ c pid dex pfl owner rest sg ix, let ms := dex :: pfl :: owner :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.initPortfolio →
    owner.key ∉ sg → coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

def UpdateOracleAuthAndBudget : Prop :=
  RefinesEv IxOp.updateOracle updateOracleHandler Chain.slot ∧
  ∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.updateOracle → coreOk c pid ms sg ix = true →
    ∃ mkt oracleAuth rest m0 m', ms = mkt :: oracleAuth :: rest ∧ c.accts mkt.key = some m0 ∧
      let b0 := Market.readBytes m0.data
      let b1 := Market.readBytes m'.data
      let newPrice := byteArrayReadU64 ix 1
      b0.oracleAuth = oracleAuth.key ∧ oracleAuth.key ∈ sg ∧ b0.status = STATUS_ACTIVE ∧
      b0.lastOracleSlot < c.slot ∧ 0 < newPrice ∧ newPrice ≤ MAX_PRICE ∧ oracleUpdateBudget b0 c.slot ix ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧ b1.markPrice = newPrice ∧ b1.lastOracleSlot = c.slot ∧
      ((b0.oiLong = 0 ∧ b0.oiShort = 0 ∧ b0.rawBasisLong = 0 ∧ b0.rawBasisShort = 0) → b1.premiumEwma = PREM_ZERO) ∧
      b1.magic = b0.magic ∧ b1.status = b0.status ∧ b1.dex = b0.dex ∧
      b1.oracleAuth = b0.oracleAuth ∧ b1.maxStaleness = b0.maxStaleness ∧
      b1.imBps = b0.imBps ∧ b1.mmBps = b0.mmBps ∧ b1.liqFeeBps = b0.liqFeeBps ∧
      b1.tradeFeeBps = b0.tradeFeeBps ∧ b1.maxMoveBps = b0.maxMoveBps ∧
      b1.maxOi = b0.maxOi ∧ b1.oiLong = b0.oiLong ∧ b1.oiShort = b0.oiShort ∧
      b1.rawBasisLong = b0.rawBasisLong ∧ b1.rawBasisShort = b0.rawBasisShort ∧
      b1.insurance = b0.insurance ∧ b1.buffer = b0.buffer ∧
      b1.realizedPool = b0.realizedPool ∧ b1.activeLegs = b0.activeLegs ∧ b1.fundingCfg = b0.fundingCfg ∧
      (∀ k, k ≠ mkt.key → (c.accts k = none → metaIsWritable ms k = false) →
        (runCore c pid ms sg ix).accts k = c.accts k)

def UpdateOracleRejectsUnauthorizedOrSameSlot : Prop :=
  ∀ c pid mkt oracleAuth rest sg ix, let ms := mkt :: oracleAuth :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.updateOracle →
    (oracleAuth.key ∉ sg ∨ m0.oracleAuth ≠ oracleAuth.key ∨ c.slot ≤ m0.lastOracleSlot ∨ m0.status ≠ STATUS_ACTIVE) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

def CreateMarketInitAndDexId : Prop :=
  ∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.createMarket → coreOk c pid ms sg ix = true →
    ∃ dex mkt mint oracleAuth rest d0 m0 d' m', ms = dex :: mkt :: mint :: oracleAuth :: rest ∧
      c.accts dex.key = some d0 ∧ c.accts mkt.key = some m0 ∧
      m0.data.size = Market.size.toNat ∧ byteArrayReadU32 m0.data 0 = 0 ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      Dex.readBytes d'.data = { Dex.readBytes d0.data with nextMarketId := (Dex.readBytes d0.data).nextMarketId + 1 } ∧
      (Dex.readBytes d'.data).nextMarketId.toNat = (Dex.readBytes d0.data).nextMarketId.toNat + 1 ∧
      (dexSolvent (Dex.readBytes d0.data) → dexSolvent (Dex.readBytes d'.data)) ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧ m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
      (Market.readBytes m'.data).magic = MAGIC_MARKET ∧ (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m'.data).adlLong = ADL_ONE ∧ (Market.readBytes m'.data).adlShort = ADL_ONE ∧
      (Market.readBytes m'.data).kLong = K_ZERO ∧ (Market.readBytes m'.data).insFronted = 0 ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → (c.accts k = none → metaIsWritable ms k = false) →
        (runCore c pid ms sg ix).accts k = c.accts k)

def CreateMarketRejectsBadParams : Prop :=
  ∀ c pid dex mkt mint oracleAuth rest sg ix, let ms := dex :: mkt :: mint :: oracleAuth :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.createMarket →
    (ix.size < 81 ∨ byteArrayReadU32 (c.acctOrEmpty mkt.key).data 0 ≠ 0) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

def CloseAccountAuthAndRentReturn : Prop :=
  RefinesModel IxOp.closeAccount closeAccountHandler.model ∧
  ∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.closeAccount → coreOk c pid ms sg ix = true →
    ∃ acc authority dest rest, ms = acc :: authority :: dest :: rest ∧ authority.key ∈ sg ∧ acc.key ≠ dest.key ∧
      let old := (c.acctOrEmpty acc.key).data
      let p0 := PortfolioHeader.readBytes old
      let m0 := Market.readBytes old
      ((p0.magic = MAGIC_PORTFOLIO ∧ p0.owner = authority.key ∧
          p0.capital = 0 ∧ p0.totalLockedMm = 0 ∧ p0.totalMm = 0 ∧ p0.totalIm = 0 ∧
          ∀ j : Nat, j < MAX_LEGS.toNat → (legAt old j).active = 0 ∧ (legAt old j).side = SIDE_FLAT) ∨
        (m0.magic = MAGIC_MARKET ∧ m0.status = STATUS_RESOLVED ∧ m0.oiLong = 0 ∧ m0.oiShort = 0 ∧
          m0.rawBasisLong = 0 ∧ m0.rawBasisShort = 0 ∧ m0.insurance = 0 ∧ m0.insFronted = 0 ∧
          m0.buffer = 0 ∧ m0.realizedPool = 0 ∧ m0.rewardAccrued = 0 ∧ m0.activeLegs = 0 ∧ m0.totalPosPnl = 0)) ∧
      (runCore c pid ms sg ix).accts acc.key = none ∧
      ((runCore c pid ms sg ix).acctOrEmpty dest.key).lamports.toNat =
        (c.acctOrEmpty acc.key).lamports.toNat + (c.acctOrEmpty dest.key).lamports.toNat ∧
      (∀ k, k ≠ acc.key → k ≠ dest.key → (c.accts k = none → metaIsWritable ms k = false) →
        (runCore c pid ms sg ix).accts k = c.accts k)

def CloseAccountRejectsUnauthorizedOrNonEmpty : Prop :=
  (∀ c pid acc authority dest rest sg ix, let ms := acc :: authority :: dest :: rest
    let p0 := PortfolioHeader.readBytes (c.acctOrEmpty acc.key).data
    let m0 := Market.readBytes (c.acctOrEmpty acc.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.closeAccount →
    (authority.key ∉ sg ∨ (p0.magic = MAGIC_PORTFOLIO ∧ (p0.owner ≠ authority.key ∨ p0.capital ≠ 0)) ∨
      (m0.magic = MAGIC_MARKET ∧ m0.status ≠ STATUS_RESOLVED)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts) ∧
  (∀ c pid acc authority dest rest sg ix, let ms := acc :: authority :: dest :: rest
    AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = IxOp.closeAccount → acc.key = dest.key →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts)

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (Ops 0, 5, 4, 2, 19) -/

def InitDexGenesisAndVaultNV : Prop :=
  ∃ c pid dex admin mint vault d0 d' v' ix,
    let ms := initDexMetas dex admin mint vault splTokenProgId systemProgId
    LocalTxSetup c ms [admin] ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.initDex ∧
    mint ≠ nativeMintPubkey ∧ c.accts dex = some d0 ∧ byteArrayReadU32 d0.data 0 = 0 ∧
    coreOk c pid ms [admin] ix = true ∧
    (runCore c pid ms [admin] ix).accts dex = some d' ∧ (runCore c pid ms [admin] ix).accts vault = some v' ∧
    (Dex.readBytes d'.data).magic = MAGIC_DEX ∧ (Dex.readBytes d'.data).quoteMint = mint ∧
    (Dex.readBytes d'.data).vaultPda = vault ∧ (Dex.readBytes d'.data).nextMarketId = 1 ∧
    dexSolvent (Dex.readBytes d'.data) ∧ v'.owner = splTokenProgId ∧ v'.splMint = mint ∧
    v'.splOwner = vault ∧ v'.splAmount = 0 ∧ v'.splDelegateOpt = 0

def InitDexRejectsAlreadyInitOrUnsignedNV : Prop :=
  ∃ c cInit pid dex admin mint vault d0 dInit ix,
    let ms := initDexMetas dex admin mint vault splTokenProgId systemProgId
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup cInit ms [admin] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.initDex ∧
    c.accts dex = some d0 ∧ byteArrayReadU32 d0.data 0 = 0 ∧
    cInit.accts dex = some dInit ∧ byteArrayReadU32 dInit.data 0 ≠ 0 ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk cInit pid ms [admin] ix = false ∧ (runCore cInit pid ms [admin] ix).accts = cInit.accts ∧
    coreOk c pid ms [admin] ix = true

def InitPortfolioFreshAndZeroLegsNV : Prop :=
  ∃ c pid dex pfl owner p0 p',
    let ms := initPortfolioMetas dex pfl owner
    let ix := initPortfolioIx
    LocalTxSetup c ms [owner] ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.initPortfolio ∧
    c.accts pfl = some p0 ∧ byteArrayReadU32 p0.data 0 = 0 ∧ coreOk c pid ms [owner] ix = true ∧
    (runCore c pid ms [owner] ix).accts pfl = some p' ∧
    (PortfolioHeader.readBytes p'.data).magic = MAGIC_PORTFOLIO ∧ (PortfolioHeader.readBytes p'.data).dex = dex ∧
    (PortfolioHeader.readBytes p'.data).owner = owner ∧ (PortfolioHeader.readBytes p'.data).capital = 0

def InitPortfolioRejectsUnsignedNV : Prop :=
  ∃ c pid dex pfl owner p0,
    let ms := initPortfolioMetas dex pfl owner
    let ix := initPortfolioIx
    LocalTxSetup c ms [] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.initPortfolio ∧
    c.accts pfl = some p0 ∧ byteArrayReadU32 p0.data 0 = 0 ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧ coreOk c pid ms [owner] ix = true

def UpdateOracleAuthAndBudgetNV : Prop :=
  ∃ c pid mkt oracleAuth m0 m' newPrice,
    let ms := updateOracleMetas mkt oracleAuth
    let ix := updateOracleIx newPrice 0 0
    LocalTxSetup c ms [oracleAuth] ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle ∧
    c.accts mkt = some m0 ∧ (Market.readBytes m0.data).oiLong = 0 ∧ (Market.readBytes m0.data).oiShort = 0 ∧
    (Market.readBytes m0.data).markPrice ≠ newPrice ∧ coreOk c pid ms [oracleAuth] ix = true ∧
    (runCore c pid ms [oracleAuth] ix).accts mkt = some m' ∧ (Market.readBytes m'.data).markPrice = newPrice ∧
    (Market.readBytes m'.data).lastOracleSlot = c.slot ∧ (Market.readBytes m'.data).premiumEwma = PREM_ZERO

def UpdateOracleRejectsUnauthorizedOrSameSlotNV : Prop :=
  ∃ c pid mkt oracleAuth m0 newPrice,
    let ms := updateOracleMetas mkt oracleAuth
    let ix := updateOracleIx newPrice 0 0
    LocalTxSetup c ms [] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle ∧
    c.accts mkt = some m0 ∧ (Market.readBytes m0.data).oracleAuth = oracleAuth ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [oracleAuth] ix = true

def CreateMarketInitAndDexIdNV : Prop :=
  ∃ c pid dex mkt mint oracleAuth d0 m0 d' m' ix,
    let ms := createMarketMetas dex mkt mint oracleAuth
    LocalTxSetup c ms [] ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.createMarket ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ byteArrayReadU32 m0.data 0 = 0 ∧
    coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧ (runCore c pid ms [] ix).accts mkt = some m' ∧
    (Dex.readBytes d'.data).nextMarketId = (Dex.readBytes d0.data).nextMarketId + 1 ∧
    (Market.readBytes m'.data).magic = MAGIC_MARKET ∧ (Market.readBytes m'.data).status = STATUS_ACTIVE

def CreateMarketRejectsBadParamsNV : Prop :=
  ∃ c pid dex mkt mint oracleAuth d0 m0 goodIx,
    let ms := createMarketMetas dex mkt mint oracleAuth
    let badIx : ByteArray := ⟨#[IxOp.createMarket]⟩
    LocalTxSetup c ms [] badIx pid ∧ 0 < badIx.size ∧ byteArrayRead badIx 0 = IxOp.createMarket ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ byteArrayReadU32 m0.data 0 = 0 ∧
    coreOk c pid ms [] badIx = false ∧ (runCore c pid ms [] badIx).accts = c.accts ∧
    coreOk c pid ms [] goodIx = true

def CloseAccountAuthAndRentReturnNV : Prop :=
  ∃ c pid pfl owner dest p0 d0 d',
    let ms := closeAccountMetas pfl owner dest
    let ix := closeAccountIx
    LocalTxSetup c ms [owner] ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.closeAccount ∧
    c.accts pfl = some p0 ∧ c.accts dest = some d0 ∧ 0 < p0.lamports.toNat ∧
    coreOk c pid ms [owner] ix = true ∧ (runCore c pid ms [owner] ix).accts pfl = none ∧
    (runCore c pid ms [owner] ix).accts dest = some d' ∧
    d'.lamports.toNat = p0.lamports.toNat + d0.lamports.toNat

def CloseAccountRejectsUnauthorizedOrNonEmptyNV : Prop :=
  ∃ c pid pfl owner dest p0,
    let ms := closeAccountMetas pfl owner dest
    let msAlias := closeAccountMetas pfl owner pfl
    let ix := closeAccountIx
    LocalTxSetup c ms [] ix pid ∧ AgaveTxBounds c msAlias [owner] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.closeAccount ∧
    c.accts pfl = some p0 ∧ (PortfolioHeader.readBytes p0.data).owner = owner ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid msAlias [owner] ix = false ∧ (runCore c pid msAlias [owner] ix).accts = c.accts ∧
    coreOk c pid ms [owner] ix = true

def AdminAndOraclePromises : Prop :=
  InitDexGenesisAndVault ∧ InitDexRejectsAlreadyInitOrUnsigned ∧
  InitPortfolioFreshAndZeroLegs ∧ InitPortfolioRejectsUnsigned ∧
  UpdateOracleAuthAndBudget ∧ UpdateOracleRejectsUnauthorizedOrSameSlot ∧
  CreateMarketInitAndDexId ∧ CreateMarketRejectsBadParams ∧
  CloseAccountAuthAndRentReturn ∧ CloseAccountRejectsUnauthorizedOrNonEmpty ∧
  InitDexGenesisAndVaultNV ∧ InitDexRejectsAlreadyInitOrUnsignedNV ∧
  InitPortfolioFreshAndZeroLegsNV ∧ InitPortfolioRejectsUnsignedNV ∧
  UpdateOracleAuthAndBudgetNV ∧ UpdateOracleRejectsUnauthorizedOrSameSlotNV ∧
  CreateMarketInitAndDexIdNV ∧ CreateMarketRejectsBadParamsNV ∧
  CloseAccountAuthAndRentReturnNV ∧ CloseAccountRejectsUnauthorizedOrNonEmptyNV

end Percolator.Core.Audit
