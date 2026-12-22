import Percolator.Core.Impl.Withdraw
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.Withdraw

Shared declarative audit combinators (`RefinesEv`, `vaultCustody`, `vaultFrame4`, `splV1Flow`,
`VaultTransferPromise`, `VaultRejectPromise`, `VaultBookNV`, `VaultRejectNV`) and Op 7
(`IxOp.withdrawCollateral`, DSL `withdrawCollateralHandler`) user-facing promises + `*NV` witnesses
directly over REAL compiled `Percolator.Core.dispatch`.
Scope: `runCore`/`coreOk` execute under `defaultCpiHandler` (classic SPL Token v1).
Token-2022 custody coverage tracks `#250`.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent
open Percolator Percolator.Core Percolator.Core.Impl

abbrev runCore (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.Core.dispatch ms sg ix

abbrev coreOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev Live (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

abbrev VaultLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  Live c ms ∧
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a →
    a.owner = splTokenProgId → a.data.size = 165 → a.splIsNative ≠ 0 → a.splAmount < a.lamports

/-- SPL Token v1 transfer authority check matching `Runtime.lean` delegate-precedence. -/
abbrev splV1AuthOk (src : ChainAcct) (auth : Pubkey) (amt : UInt64) : Prop :=
  (src.splOwner = auth ∧ (src.splDelegateOpt ≠ 1 ∨ src.splDelegate ≠ auth)) ∨
    (src.splDelegateOpt = 1 ∧ src.splDelegate = auth ∧ amt ≤ src.splDelegatedAmount)

/-- Canonical 7-account wire order `[dex, state, auth, tok, mint, vault, tokProg]`. -/
abbrev vault7Metas (dex st auth tokA mint vault : Pubkey) (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨st, true⟩, ⟨auth, false⟩, ⟨tokA, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩]

/-- Direct refinement of REAL compiled `Core.dispatch` to a declarative `Contract` model. -/
abbrev RefinesModel {n : Nat} (op : UInt8) (model : Query.Inputs (Fin n) → UInt64 → Contract)
    (slotOf : Chain → UInt64 := fun _ => 0) (lenOk : Nat → Prop := fun m => n ≤ m) : Prop :=
  ∀ c pid ms sg ix (hLen : n ≤ ms.length), lenOk ms.length →
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = op →
    (model (Query.inputs c ms sg ix pid (VerifiedHandler.prefixIndex n hLen)) (slotOf c)).Outcome
      (fun _ _ => False) ⟨pid, ms, sg⟩ c (coreOk c pid ms sg ix) (runCore c pid ms sg ix).accts
abbrev RefinesEv {n : Nat} {len : UInt64} {α β : Type} (op : UInt8)
    (h : VerifiedHandlerEv (Fin n) len α β) (slotOf : Chain → UInt64 := fun _ => 0)
    (lenOk : Nat → Prop := fun m => n ≤ m) : Prop := RefinesModel op h.model slotOf lenOk
abbrev RefinesNEv {k n : Nat} {len : UInt64} {α β : Type} (op : UInt8)
    (h : DslMultiWrite.VerifiedHandlerNEv k (Fin n) len α β) (slotOf : Chain → UInt64 := fun _ => 0)
    (lenOk : Nat → Prop := fun m => n ≤ m) : Prop := RefinesModel op h.model slotOf lenOk

/-- Pinned DEX vault/mint custody guard shared across all SPL vault ops. -/
abbrev vaultCustody (c : Chain) (d0 : Dex) (mint vault tok : Pubkey) : Prop :=
  vault = d0.vaultPda ∧ mint = d0.quoteMint ∧
  (tok = splTokenProgId ∨ tok = splToken2022ProgId) ∧
  (c.acctOrEmpty mint).owner = tok ∧ (c.acctOrEmpty vault).owner = tok

/-- Unconditional 4-account non-target data/owner frame for SPL CPI vault ops. -/
abbrev vaultFrame4 (c c' : Chain) (k1 k2 k3 k4 : Pubkey) : Prop :=
  (∀ k a, k ≠ k1 → k ≠ k2 → k ≠ k3 → k ≠ k4 → c.accts k = some a →
    ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
  (∀ k, k ≠ k1 → k ≠ k2 → k ≠ k3 → k ≠ k4 → c.accts k = none →
    ∀ a', c'.accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)

/-- Market oracle freshness at `slot`: `slot ≤ m.lastOracleSlot + m.maxStaleness`. -/
abbrev mktOracleFresh (m : Market) (slot : UInt64) : Prop :=
  slot.toNat ≤ m.lastOracleSlot.toNat + m.maxStaleness.toNat

/-- Exact SPL token debit/credit transfer between `src` and `dst`. -/
abbrev splXfer (c c' : Chain) (src dst : Pubkey) (amt : UInt64) : Prop :=
  (∃ s', c'.accts src = some s' ∧ amt.toNat ≤ (c.acctOrEmpty src).splAmount.toNat ∧
    s'.splAmount = (c.acctOrEmpty src).splAmount - amt) ∧
  (∃ d', c'.accts dst = some d' ∧ (c.acctOrEmpty dst).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
    d'.splAmount = (c.acctOrEmpty dst).splAmount + amt)

/-- Classic SPL Token v1 exact transfer debit/credit + full non-target account frame. -/
abbrev splV1Flow (c c' : Chain) (src dst k1 k2 : Pubkey) (amt : UInt64) : Prop :=
  splXfer c c' src dst amt ∧
  (∀ k a, k ≠ k1 → k ≠ k2 → k ≠ src → k ≠ dst → c.accts k = some a → c'.accts k = some a)

/-- Unified backward books, auth, custody, solvency, frame & SPL v1 transfer promise for all 7 vault ops. -/
abbrev VaultTransferPromise (op : UInt8) (isDeposit : Bool)
    (mkMs : TxAccMeta → TxAccMeta → TxAccMeta → TxAccMeta → TxAccMeta → TxAccMeta →
      TxAccMeta → List TxAccMeta → List TxAccMeta)
    (amtOf : ByteArray → ByteArray → UInt64)
    (guard : Pubkey → Pubkey → ByteArray → UInt64 → Prop)
    (dexBound : Dex → UInt64 → Prop) (dexNext : Dex → UInt64 → Dex)
    (stPost : ByteArray → ByteArray → UInt64 → Prop) : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = op → coreOk c pid ms sg ix = true →
    ∃ dex st auth tokA mint vault tok rest d' s',
      ms = mkMs dex st auth tokA mint vault tok rest ∧
      let amt := amtOf (c.acctOrEmpty st.key).data ix
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let src := if isDeposit then tokA.key else vault.key
      let dst := if isDeposit then vault.key else tokA.key
      0 < amt ∧ guard dex.key auth.key (c.acctOrEmpty st.key).data amt ∧ auth.key ∈ sg ∧
      vaultCustody c d0 mint.key vault.key tok.key ∧
      dexBound d0 amt ∧ (if isDeposit then d0.vaultBalance.toNat + amt.toNat < 2 ^ 64 else amt ≤ d0.vaultBalance) ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧ Dex.readBytes d'.data = dexNext d0 amt ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (runCore c pid ms sg ix).accts st.key = some s' ∧ stPost (c.acctOrEmpty st.key).data s'.data amt ∧
      vaultFrame4 c (runCore c pid ms sg ix) dex.key st.key src dst ∧
      (tok.key = splTokenProgId →
        (if isDeposit then splV1AuthOk (c.acctOrEmpty src) auth.key amt else True) ∧
        splV1Flow c (runCore c pid ms sg ix) src dst dex.key st.key amt)

/-- Unified unauthorized / invalid-input rejection promise for all 7 vault ops. -/
abbrev VaultRejectPromise (op : UInt8)
    (mkMs : TxAccMeta → TxAccMeta → TxAccMeta → TxAccMeta → TxAccMeta → TxAccMeta →
      TxAccMeta → List TxAccMeta → List TxAccMeta)
    (bad : Pubkey → ByteArray → ByteArray → List Pubkey → Prop) : Prop :=
  ∀ c pid dex st auth tokA mint vault tok rest sg ix,
    let ms := mkMs dex st auth tokA mint vault tok rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = op →
    bad auth.key (c.acctOrEmpty st.key).data ix sg →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-- Shared concrete book/solvency/SPL-flow predicate for a single classic SPL v1 vault tx. -/
abbrev VaultBookBody (op : UInt8) (isDeposit : Bool)
    (ms : List TxAccMeta) (ix : ByteArray)
    (dexBucket : Dex → UInt64) (stBucket : ByteArray → UInt64)
    (c : Chain) (pid dex st auth tokA vault : Pubkey)
    (d0 s0 a0 b0 d' s' a' b' : ChainAcct) (amt : UInt64) : Prop :=
  let src := if isDeposit then tokA else vault
  let dst := if isDeposit then vault else tokA
  let delta : UInt64 → UInt64 → UInt64 := if isDeposit then (· + ·) else (· - ·)
  LocalTxSetup c ms [auth] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
  0 < ix.size ∧ byteArrayRead ix 0 = op ∧ 0 < amt ∧
  c.accts dex = some d0 ∧ c.accts st = some s0 ∧ c.accts src = some a0 ∧ c.accts dst = some b0 ∧
  dexSolvent (Dex.readBytes d0.data) ∧ coreOk c pid ms [auth] ix = true ∧
  (runCore c pid ms [auth] ix).accts dex = some d' ∧ (runCore c pid ms [auth] ix).accts st = some s' ∧
  (runCore c pid ms [auth] ix).accts src = some a' ∧ (runCore c pid ms [auth] ix).accts dst = some b' ∧
  (Dex.readBytes d'.data).vaultBalance = delta (Dex.readBytes d0.data).vaultBalance amt ∧
  dexBucket (Dex.readBytes d'.data) = delta (dexBucket (Dex.readBytes d0.data)) amt ∧
  stBucket s'.data = delta (stBucket s0.data) amt ∧
  a'.splAmount = a0.splAmount - amt ∧ b'.splAmount = b0.splAmount + amt ∧
  dexSolvent (Dex.readBytes d'.data)

/-- Unified concrete outer-existential NV witness schema for all 7 vault book promises. -/
abbrev VaultBookNV (op : UInt8) (isDeposit : Bool)
    (mkMs : Pubkey → Pubkey → Pubkey → Pubkey → Pubkey → Pubkey → List TxAccMeta)
    (dexBucket : Dex → UInt64) (stBucket : ByteArray → UInt64)
    (mkIx : UInt64 → ByteArray := amountIx op) : Prop :=
  ∃ c pid dex st auth tokA mint vault d0 s0 a0 b0 d' s' a' b' amt,
    VaultBookBody op isDeposit (mkMs dex st auth tokA mint vault) (mkIx amt)
      dexBucket stBucket c pid dex st auth tokA vault d0 s0 a0 b0 d' s' a' b' amt

/-- Unified concrete outer-existential NV witness schema for vault rejection promises. -/
abbrev VaultRejectNV (op : UInt8)
    (mkMs : Pubkey → Pubkey → Pubkey → Pubkey → Pubkey → Pubkey → List TxAccMeta)
    (stPred : Pubkey → Pubkey → ByteArray → Prop)
    (mkIx : UInt64 → ByteArray := amountIx op) : Prop :=
  ∃ c pid dex st auth tokA mint vault s0 amt,
    let ms := mkMs dex st auth tokA mint vault
    let ix := mkIx amt
    LocalTxSetup c ms [] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = op ∧
    c.accts st = some s0 ∧ stPred dex auth s0.data ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [auth] ix = true

/-- Sum of a leg field across all active leg slots `0..7` of raw portfolio bytes `d`. -/
def sumActiveLegField (f : Leg → UInt64) (d : ByteArray) : Nat :=
  (List.range MAX_LEGS.toNat).foldl
    (fun acc j =>
      let l := legAt d j
      if l.active = 0 then acc else acc + (f l).toNat) 0

/-- Exact synchronization of portfolio header margin totals with its 8 leg slots,
    plus zero cached/locked margins on inactive or flat leg slots (C14 invariant). -/
def pflTotalsExact (d : ByteArray) : Prop :=
  let h := PortfolioHeader.readBytes d
  h.totalLockedMm.toNat = sumActiveLegField Leg.lockedMm d ∧
  h.totalMm.toNat = sumActiveLegField Leg.cachedMm d ∧
  h.totalIm.toNat = sumActiveLegField Leg.cachedIm d ∧
  ∀ j, j < MAX_LEGS.toNat →
    let l := legAt d j
    (l.active = 0 ∨ l.side = SIDE_FLAT) →
      l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0

abbrev stdVaultMs (dex st auth tokA mint vlt tok : TxAccMeta) (rest : List TxAccMeta) : List TxAccMeta :=
  dex :: st :: auth :: tokA :: mint :: vlt :: tok :: rest

/-! ### Op 7 (`WithdrawCollateral` — DSL `withdrawCollateralHandler`) Promises & `*NV` -/

def WithdrawCollateralBooksAndOwner : Prop :=
  VaultTransferPromise IxOp.withdrawCollateral false stdVaultMs (fun _ ix => byteArrayReadU64 ix 1)
    (fun _ auth pData amt =>
      let p0 := PortfolioHeader.readBytes pData
      p0.owner = auth ∧ amt ≤ p0.capital ∧ p0.totalIm.toNat ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat)
    (fun d0 amt => amt ≤ d0.totalCapital)
    (fun d0 amt => { d0 with vaultBalance := d0.vaultBalance - amt, totalCapital := d0.totalCapital - amt })
    (fun p0Data p'Data amt =>
      PortfolioHeader.readBytes p'Data = { PortfolioHeader.readBytes p0Data with
        capital := (PortfolioHeader.readBytes p0Data).capital - amt } ∧
      ∀ j : Nat, j < MAX_LEGS.toNat → legAt p'Data j = legAt p0Data j)

def WithdrawCollateralIMAtCurrentMarks : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.withdrawCollateral → coreOk c pid ms sg ix = true →
    ∃ dex pfl owner destTok mint vault tok rest pAcct,
      ms = stdVaultMs dex pfl owner destTok mint vault tok rest ∧
      c.accts pfl.key = some pAcct ∧ pAcct.owner = pid ∧ pAcct.data.size = PflOff.size.toNat ∧
      (PortfolioHeader.readBytes pAcct.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes pAcct.data).dex = dex.key ∧
      let amt := byteArrayReadU64 ix 1
      let p0 := PortfolioHeader.readBytes pAcct.data
      (∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt pAcct.data j) = true →
        (legAt pAcct.data j).cachedIm.toNat =
          legExpIm (legAt pAcct.data j) (Market.readBytes (c.acctOrEmpty (legAt pAcct.data j).market).data)) ∧
      (pflTotalsExact pAcct.data →
        sumOpenExpIm c pAcct.data ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat)

def WithdrawCollateralRejectsUnsigned : Prop :=
  VaultRejectPromise IxOp.withdrawCollateral stdVaultMs fun owner pData ix sg =>
    owner ∉ sg ∨ (9 ≤ ix.size ∧
      let amt := byteArrayReadU64 ix 1
      let p0 := PortfolioHeader.readBytes pData
      amt = 0 ∨ p0.capital < amt ∨ (p0.capital - amt).toNat + p0.totalLockedMm.toNat < p0.totalIm.toNat)

def WithdrawCollateralBooksAndOwnerNV : Prop :=
  VaultBookNV IxOp.withdrawCollateral false (fun d p o dst m v => withdrawMetas d p o dst m v)
    Dex.totalCapital (fun bs => (PortfolioHeader.readBytes bs).capital)

def WithdrawCollateralIMAtCurrentMarksNV : Prop :=
  ∃ c pid dex pfl owner destTok mint vault mkt d0 p0 m0 p' amt,
    let ms := withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]
    let ix := withdrawIx amt
    LocalTxSetup c ms [owner] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawCollateral ∧ 0 < amt ∧
    c.accts dex = some d0 ∧ c.accts pfl = some p0 ∧ c.accts mkt = some m0 ∧
    2800 ≤ (Market.readBytes m0.data).mmBps.toNat ∧
    isOpenLeg (legAt p0.data 0) = true ∧ (legAt p0.data 0).market = mkt ∧
    0 < sumOpenExpIm c p0.data ∧ pflTotalsExact p0.data ∧
    coreOk c pid ms [owner] ix = true ∧ (runCore c pid ms [owner] ix).accts pfl = some p' ∧
    sumOpenExpIm c p0.data ≤
      (PortfolioHeader.readBytes p'.data).capital.toNat + (PortfolioHeader.readBytes p0.data).totalLockedMm.toNat

def WithdrawCollateralRejectsUnsignedNV : Prop :=
  ∃ c pid dex pfl owner destTok mint vault mkt p0 amt,
    let ms := withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]
    let ix := withdrawIx amt
    LocalTxSetup c ms [] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawCollateral ∧
    c.accts pfl = some p0 ∧ (PortfolioHeader.readBytes p0.data).owner = owner ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [owner] ix = true

end Percolator.Core.Audit
