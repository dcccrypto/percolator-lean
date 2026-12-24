import Percolator.Vault.Impl.VaultPause
import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.DslPdaStoredBump

/-!
# Percolator.Vault.Impl.VaultSetMatcher

Op 1 names the vault's AMM context, once: Core binds it to the vault's portfolio. The vault account's key signs. The
program writes nothing. Accounts: vault, portfolio, authority, Core, context. Nothing dispatches to it yet.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop
open LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher

/-- The markets the vault was created with, and how many. -/
structure VaultMarkets where
  count : UInt64
  m0 : UInt64
  m1 : UInt64
  m2 : UInt64
  m3 : UInt64
  m4 : UInt64
  m5 : UInt64
  m6 : UInt64
  m7 : UInt64

/-- Is `m` one of the first `v.count` markets of the vault? -/
@[inline] def VaultMarkets.has (v : VaultMarkets) (m : UInt64) : Bool :=
  (0 < v.count && m == v.m0) || (1 < v.count && m == v.m1) || (2 < v.count && m == v.m2) ||
  (3 < v.count && m == v.m3) || (4 < v.count && m == v.m4) || (5 < v.count && m == v.m5) ||
  (6 < v.count && m == v.m6) || (7 < v.count && m == v.m7)

@[inline] def vaultMarkets {l : Nat} : Query (Fin 5) l VaultMarkets := do
  let count := (← byte 0 PvOff.allowedCount).toUInt64
  let m0 ← word 0 PvOff.allowedMarkets
  let m1 ← word 0 (PvOff.allowedMarkets + 8)
  let m2 ← word 0 (PvOff.allowedMarkets + 16)
  let m3 ← word 0 (PvOff.allowedMarkets + 24)
  let m4 ← word 0 (PvOff.allowedMarkets + 32)
  let m5 ← word 0 (PvOff.allowedMarkets + 40)
  let m6 ← word 0 (PvOff.allowedMarkets + 48)
  let m7 ← word 0 (PvOff.allowedMarkets + 56)
  return ⟨count, m0, m1, m2, m3, m4, m5, m6, m7⟩

/-- The market ids of the context, and its per-market tables. -/
@[inline] def ctxMarkets : SlotTable (Fin 5) := .mk' 4 AmmOff.allowedMarkets.toNat 8 8
@[inline] def ctxFeeds : SlotTable (Fin 5) := .mk' 4 AmmOff.slotsBase.toNat AmmOff.slotStride.toNat 8

/-- Market `j` of the context, if it quotes one, is a market of the vault and has a standard feed: confidence at most
    5% and a price age of 1 to 300 slots. -/
@[inline] def ctxMarketOk {l : Nat} (v : VaultMarkets) (count : UInt64) (j : Fin 8) : Query (Fin 5) l Unit := do
  let m ← ctxMarkets.word j 0
  let feed ← ctxFeeds.byte j AmmSlotOff.feedType.toNat
  let age ← ctxFeeds.word j AmmSlotOff.maxFeedAge.toNat
  let conf ← ctxFeeds.word j AmmSlotOff.maxConfBps.toNat
  if UInt64.ofNat j.val < count then
    check (v.has m) VErr.marketNotAllowed
    check (feed != OracleAdapter.FEED_CUSTOM && conf <= 500 && 1 <= age && age <= 300) VErr.matcherNotAllowed
  else
    Pure.pure ()

/-- The context is of the vault's matcher program and quotes this vault's portfolio on its Core program and DEX, only
    markets of the vault, within the bounds; a pause of it takes effect at once. -/
@[inline] def boundContext {l : Nat} : Query (Fin 5) l Unit := do
  check (← same (.owner 4) (.field 0 PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
  exactSize 4 AmmOff.size
  check ((← tag 4 AmmOff.magic) == MAGIC_MRET) VErr.matcherNotAllowed
  check (← same (.field 4 AmmOff.percolatorProg) (.field 0 PvOff.percProg)) VErr.progMismatch
  check (← same (.field 4 AmmOff.dex) (.field 0 PvOff.dex)) PErr.dexMismatch
  check (← same (.field 4 AmmOff.lpPfl) (.field 0 PvOff.vaultPortfolio)) VErr.pflMismatch
  requireLamports 4
  let v ← vaultMarkets
  let count := (← byte 4 AmmOff.allowedCount).toUInt64
  check (1 <= count && count <= MAX_LEGS && 1 <= v.count && v.count <= MAX_LEGS) VErr.marketNotAllowed
  ctxMarkets.allSlots (ctxMarketOk v count)
  let spread ← word 4 AmmOff.baseSpreadBps
  let conf ← word 4 AmmOff.confMultBps
  let util ← word 4 AmmOff.maxUtilBps
  check (1 <= spread && 10000 <= conf && 1 <= util && util <= 20000) VErr.matcherNotAllowed
  check ((← word 4 AmmOff.cooldownSlots) == 0) VErr.matcherNotAllowed

/-- The portfolio is the vault's and has no matcher context yet. -/
def setMatcherRead : Query (Fin 5) 1 Unit := do
  exactSize 0 PvOff.size
  check (← same (.account 3) (.field 0 PvOff.percProg)) VErr.progMismatch
  check (← same (.account 1) (.field 0 PvOff.vaultPortfolio)) VErr.pflMismatch
  exactSize 1 PflOff.size
  let w0 ← word 1 PflOff.matcherCtx
  let w1 ← word 1 (PflOff.matcherCtx + 8)
  let w2 ← word 1 (PflOff.matcherCtx + 16)
  let w3 ← word 1 (PflOff.matcherCtx + 24)
  check (w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0) PErr.unauthorized
  boundContext

/-- The vault's authority: the address of `"pvlt"`, the vault and the bump in the vault's record. -/
def vaultAuthority : PdaCheck (Fin 5) where
  tag     := TAG_PV_AUTH
  seed1   := .account 0
  account := 2

/-- Core's Op 22, signed by the vault's authority: bind the context to the portfolio. -/
def bindCall : BoundCpiSpecExt (Fin 5) Unit Unit :=
  .unsigned (.field 0 PvOff.percProg) 3 256 16
    (fun _ _ _ => IxBytes.u8 22 IxBytes.nil)
    (fun _ _ _ => BoundEntries.cons 1 true false
      (BoundEntries.cons 2 false true (BoundEntries.cons 4 false false BoundEntries.nil)))

def setMatcher (_now : UInt64) : VerifiedHandlerN 0 (Fin 5) 1 Unit Unit where
  targets := fun i => i.elim0
  specs := [(0, { vaultSpec with signer := true, writable := false }),
    (1, { writable := true, owner := .account 3, minSize := PflOff.size,
          tag := some (PflOff.magic, MAGIC_PORTFOLIO), errTag := PErr.invalidMagic })]
  errAlias := PErr.aliasedAccounts
  read := setMatcherRead
  compute := fun _ _ => Pure.pure ()
  fields := fun i => i.elim0
  event := fun _ slot _ => ⟨1, slot, 0, 0, 0⟩

def setMatcherEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry (vaultAuthority.storedBump (holder := 0) (off := 4)) setMatcher bindCall
    (dupErr := PErr.aliasedAccounts) (input := input))

end Percolator.PercolatorVault.Queue
