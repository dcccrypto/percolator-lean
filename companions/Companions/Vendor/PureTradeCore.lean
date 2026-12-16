/-
  Percolator.Verify.PureTradeCore — standalone pure-Lean record model of `Program.tradeCore`,
  `tradeNettedCore` (mode 4), `handleTrade` (Op 11) and `handleTradeWithMatcher` (Op 23).
-/
namespace Percolator.Verify.PureTradeCore

abbrev POS : Nat := 1000000
abbrev ADL1 : Nat := 1000000000
abbrev BPS : Nat := 10000
abbrev KSC : Nat := 10000
abbrev MAXRAW : Nat := 10000000000000000
abbrev MAXNOT : Nat := 100000000000000000
abbrev MAXPRICE : Nat := 1000000000000

/-! ### Records -/

structure PureDex where
  vault : Nat
  totalCapital : Nat
  totalInsurance : Nat
  totalResidual : Nat
  totalRewards : Nat
  totalBuffer : Nat

structure PureMarket where
  status : Nat
  lastOracleSlot : Nat
  maxStaleness : Nat
  markPrice : Nat
  imBps : Nat
  mmBps : Nat
  minMm : Nat
  tradeFeeBps : Nat
  maxOi : Nat
  maxFrontBps : Nat
  oiLong : Nat
  oiShort : Nat
  rawBasisLong : Nat
  rawBasisShort : Nat
  adlLong : Nat
  adlShort : Nat
  kLong : Nat
  kShort : Nat
  totalPosPnl : Nat
  realizedPool : Nat
  insurance : Nat
  insFronted : Nat
  rewardAccrued : Nat

structure PurePflHdr where
  capital : Nat
  totalLockedMm : Nat
  totalMm : Nat
  totalIm : Nat

structure PureLeg where
  side : Nat
  rawBasis : Nat
  entryK : Nat
  posPnl : Nat
  cachedMm : Nat
  cachedIm : Nat
  lockedMm : Nat
  lastRefresh : Nat

structure PurePortfolio where
  hdr : PurePflHdr
  legs : Nat → PureLeg

structure World where
  dex : PureDex
  mkts : Nat → PureMarket
  pa : PurePortfolio
  pb : PurePortfolio

structure Env where
  j : Nat
  cur : Nat

def upd {α : Type} (l : Nat → α) (j : Nat) (x : α) : Nat → α := fun i => if i = j then x else l i
def sumR (f : PureLeg → Nat) (l : Nat → PureLeg) : Nat → Nat
  | 0 => 0
  | n + 1 => sumR f l n + f (l n)

/-! ### Invariants -/

def bucketConserved (d : PureDex) : Prop :=
  d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer = d.vault
def mktPnlSolvent (m : PureMarket) : Prop :=
  m.totalPosPnl ≤ m.realizedPool + m.insFronted ∧ m.insFronted ≤ m.insurance
def oiBalanced (m : PureMarket) : Prop := m.oiLong = m.oiShort
def pflMmExact (p : PurePortfolio) : Prop :=
  p.hdr.totalLockedMm = sumR (fun l => l.lockedMm) p.legs 8 ∧
  p.hdr.totalMm = sumR (fun l => l.cachedMm) p.legs 8 ∧
  p.hdr.totalIm = sumR (fun l => l.cachedIm) p.legs 8
def frontCap (m : PureMarket) : Prop :=
  m.insFronted * BPS ≤ (m.insurance + m.insFronted) * m.maxFrontBps ∧ m.maxFrontBps ≤ 5000
def MktInv (m : PureMarket) : Prop :=
  m.totalPosPnl ≤ m.realizedPool + m.insFronted ∧ frontCap m ∧ oiBalanced m
def kOf (m : PureMarket) (side : Nat) : Nat := if side = 1 then m.kLong else m.kShort
def adlOf (m : PureMarket) (side : Nat) : Nat := if side = 1 then m.adlLong else m.adlShort
def Settled (m : PureMarket) (l : PureLeg) : Prop := l.side = 0 ∨ l.entryK = kOf m l.side

structure Inv (w : World) : Prop where
  bucket : bucketConserved w.dex
  mkt : ∀ i, i < 8 → MktInv (w.mkts i)
  setA : ∀ i, i < 8 → Settled (w.mkts i) (w.pa.legs i)
  setB : ∀ i, i < 8 → Settled (w.mkts i) (w.pb.legs i)
  mmA : pflMmExact w.pa
  mmB : pflMmExact w.pb

/-! ### Arithmetic kernels -/

def cdiv (a d : Nat) : Nat := (a + d - 1) / d
def mulDivCeil (a b d : Nat) : Nat := cdiv (a * b) d
def marginReq (eff mark bps : Nat) : Nat := if eff = 0 then 0 else mulDivCeil (mulDivCeil eff mark POS) bps BPS
def marginFloor (eff mark bps fl : Nat) : Nat :=
  if eff = 0 then 0 else if marginReq eff mark bps < fl then fl else marginReq eff mark bps
def deriveAdl (oi raw : Nat) : Nat := if raw = 0 ∨ raw ≤ oi then ADL1 else ADL1 * oi / raw
def postAdlRawAdd (qty oi raw : Nat) : Option Nat :=
  if raw = 0 then some qty else if oi = 0 then none else if oi = raw then some qty
  else if oi < raw then some (if qty * raw / oi < qty then qty else qty * raw / oi) else none
def proportionalRawRed (qty rLeg rSide oi : Nat) : Nat :=
  if oi = 0 ∨ rSide = 0 then rLeg else if oi = rSide then min qty rLeg
  else min (if mulDivCeil qty rSide oi = 0 then 1 else mulDivCeil qty rSide oi) rLeg
def sideCapAndRed (oi rMkt rLeg qty : Nat) : Option Nat :=
  if qty ≤ oi ∧ 0 < rLeg ∧ 0 < rMkt then
    let cap := if oi = rMkt then min rLeg oi else min (rLeg * oi / rMkt) oi
    if qty ≤ cap then
      let red := if qty = cap then rLeg else proportionalRawRed qty rLeg rMkt oi
      if 0 < red ∧ red ≤ rLeg ∧ red ≤ rMkt then some red else none
    else none
  else none
def legEff (m : PureMarket) (l : PureLeg) : Nat :=
  if l.side = 0 ∨ l.rawBasis = 0 then 0 else l.rawBasis * adlOf m l.side / ADL1
abbrev oracleFresh (m : PureMarket) (cur : Nat) : Prop :=
  (if m.lastOracleSlot ≤ cur then cur - m.lastOracleSlot else 0) ≤ m.maxStaleness
def imOk (cur : Nat) (p : PurePortfolio) : Bool :=
  (List.range 8).all (fun i =>
    (p.legs i).side == 0 || ((p.legs i).lastRefresh == cur && decide ((p.legs i).cachedMm ≤ (p.legs i).lockedMm)))
  && decide (p.hdr.totalIm ≤ p.hdr.capital + p.hdr.totalLockedMm)

/-! ### World accessors -/

def World.pfl (w : World) (b : Bool) : PurePortfolio := if b then w.pa else w.pb
def World.setPfl (w : World) (b : Bool) (p : PurePortfolio) : World :=
  if b then { w with pa := p } else { w with pb := p }
def World.leg (w : World) (e : Env) (b : Bool) : PureLeg := (w.pfl b).legs e.j
def World.put (w : World) (e : Env) (b : Bool) (h : PurePflHdr) (x : PureLeg) : World :=
  w.setPfl b ⟨h, upd (w.pfl b).legs e.j x⟩
def World.setMkt (w : World) (e : Env) (m : PureMarket) : World := { w with mkts := upd w.mkts e.j m }
def World.setDex (w : World) (d : PureDex) : World := { w with dex := d }
def World.setCap (w : World) (b : Bool) (c : Nat) : World :=
  w.setPfl b ⟨{ (w.pfl b).hdr with capital := c }, (w.pfl b).legs⟩
def swapW (w : World) : World := { w with pa := w.pb, pb := w.pa }

abbrev St := World → Option World
def kc (f g : St) : St := fun w => f w >>= g
infixr:55 " ⟫ " => kc
def withVal {α : Type} (v : World → Option α) (g : α → St) : St := fun w => (v w).bind (fun r => g r w)
def viaSwap (f : St) : St := fun w => (f (swapW w)).map swapW
def guardW (c : World → Prop) [∀ w, Decidable (c w)] (f : St) : St := fun w => if c w then f w else none

/-! ### Stages -/

def newMmOf (m : PureMarket) (l : PureLeg) : Nat :=
  if (l.side ≠ 0 ∧ 0 < l.rawBasis) ∧ marginFloor (legEff m l) m.markPrice m.mmBps m.minMm < m.minMm
  then m.minMm else marginFloor (legEff m l) m.markPrice m.mmBps m.minMm
def newImOf (m : PureMarket) (l : PureLeg) : Nat :=
  if (l.side ≠ 0 ∧ 0 < l.rawBasis) ∧ marginFloor (legEff m l) m.markPrice m.imBps m.minMm < m.minMm
  then m.minMm else marginFloor (legEff m l) m.markPrice m.imBps m.minMm

def syncLeg (e : Env) (b : Bool) (w : World) : Option World :=
  let m := w.mkts e.j; let l := w.leg e b; let h := (w.pfl b).hdr
  let totMm := (if l.cachedMm ≤ h.totalMm then h.totalMm - l.cachedMm else 0) + newMmOf m l
  let totIm := (if l.cachedIm ≤ h.totalIm then h.totalIm - l.cachedIm else 0) + newImOf m l
  let l1 : PureLeg := { l with cachedMm := newMmOf m l, cachedIm := newImOf m l, lastRefresh := e.cur }
  if newMmOf m l < l.lockedMm then
    if l.lockedMm - newMmOf m l ≤ h.totalLockedMm then
      some (w.put e b { capital := h.capital + (l.lockedMm - newMmOf m l),
                        totalLockedMm := h.totalLockedMm - (l.lockedMm - newMmOf m l),
                        totalMm := totMm, totalIm := totIm } { l1 with lockedMm := newMmOf m l })
    else none
  else
    let top := min (newMmOf m l - l.lockedMm) h.capital
    some (w.put e b { capital := h.capital - top, totalLockedMm := h.totalLockedMm + top,
                      totalMm := totMm, totalIm := totIm } { l1 with lockedMm := l.lockedMm + top })

structure LossSplit where
  burn : Nat
  freeDeb : Nat
  lockDeb : Nat
  short : Nat

def lossSplit (loss pnl cap lock : Nat) : LossSplit :=
  ⟨min loss pnl, min (loss - min loss pnl) cap, min (loss - min loss pnl - min (loss - min loss pnl) cap) lock,
   loss - min loss pnl - min (loss - min loss pnl) cap -
     min (loss - min loss pnl - min (loss - min loss pnl) cap) lock⟩

def settleLoss (e : Env) (b : Bool) (kS loss : Nat) (w : World) : Option World :=
  let m := w.mkts e.j; let l := w.leg e b; let h := (w.pfl b).hdr; let d := w.dex
  let s := lossSplit loss l.posPnl h.capital l.lockedMm
  let capDeb := s.freeDeb + s.lockDeb; let repay := min capDeb m.insFronted
  if 0 < s.short then none
  else if s.burn ≤ m.totalPosPnl ∧ s.lockDeb ≤ h.totalLockedMm ∧ capDeb ≤ d.totalCapital then
    some (((w.put e b { h with capital := h.capital - s.freeDeb, totalLockedMm := h.totalLockedMm - s.lockDeb }
        { l with entryK := kS, posPnl := l.posPnl - s.burn, lockedMm := l.lockedMm - s.lockDeb }).setMkt e
      { m with totalPosPnl := m.totalPosPnl - s.burn, insFronted := m.insFronted - repay,
               insurance := m.insurance + repay, realizedPool := m.realizedPool + (capDeb - repay) }).setDex
      { d with totalCapital := d.totalCapital - capDeb, totalInsurance := d.totalInsurance + repay,
               totalResidual := d.totalResidual + (capDeb - repay) })
  else none

def settleK (e : Env) (b : Bool) (w : World) : Option World :=
  let m := w.mkts e.j; let l := w.leg e b; let h := (w.pfl b).hdr
  if l.side = 0 ∨ l.rawBasis = 0 then some w
  else let kS := kOf m l.side
    if l.entryK < kS then
      let gain := l.rawBasis * (kS - l.entryK) / (POS * KSC)
      some (((w.put e b h { l with entryK := kS, posPnl := l.posPnl + gain }).setMkt e
        { m with totalPosPnl := m.totalPosPnl + gain }).setDex w.dex)
    else if kS < l.entryK then settleLoss e b kS (mulDivCeil l.rawBasis (l.entryK - kS) (POS * KSC)) w
    else some w

def payWinner (e : Env) (b : Bool) (pp fromR fromIns : Nat) (w : World) : World :=
  let m := w.mkts e.j; let l := w.leg e b; let h := (w.pfl b).hdr; let d := w.dex
  (((w.put e b { h with capital := h.capital + pp } { l with posPnl := 0 }).setMkt e
    { m with realizedPool := m.realizedPool - fromR, insurance := m.insurance - fromIns,
             insFronted := m.insFronted + fromIns, totalPosPnl := m.totalPosPnl - pp }).setDex
    { d with totalCapital := d.totalCapital + pp, totalResidual := d.totalResidual - fromR,
             totalInsurance := d.totalInsurance - fromIns })

def realizeLeg (e : Env) (b : Bool) (w : World) : Option World :=
  let m := w.mkts e.j; let pp := (w.leg e b).posPnl; let d := w.dex
  if pp = 0 ∨ m.status ≠ 0 then some w
  else if m.totalPosPnl ≤ m.realizedPool ∧ 0 < m.totalPosPnl then
    if pp ≤ m.realizedPool ∧ pp ≤ m.totalPosPnl ∧ pp ≤ d.totalResidual then some (payWinner e b pp pp 0 w) else none
  else if 0 < m.maxFrontBps ∧ 0 < m.totalPosPnl then
    let nav := m.insurance + m.insFronted
    let capIns := if m.maxFrontBps = BPS then nav else nav * m.maxFrontBps / BPS
    let availIns := if m.insFronted < capIns then min (capIns - m.insFronted) m.insurance else 0
    if m.totalPosPnl ≤ m.realizedPool + availIns ∧ pp ≤ m.totalPosPnl then
      if min pp m.realizedPool ≤ d.totalResidual ∧ pp - min pp m.realizedPool ≤ m.insurance ∧
         pp - min pp m.realizedPool ≤ d.totalInsurance then
        some (payWinner e b pp (min pp m.realizedPool) (pp - min pp m.realizedPool) w)
      else none
    else some w
  else some w

def settleLeg (e : Env) (b : Bool) : St := settleK e b ⟫ realizeLeg e b ⟫ syncLeg e b

def xferCap (payer : Bool) (sp : Nat) (w : World) : Option World :=
  if sp = 0 then some w else if sp ≤ (w.pfl payer).hdr.capital then
    some ((w.setCap payer ((w.pfl payer).hdr.capital - sp)).setCap (!payer) ((w.pfl (!payer)).hdr.capital + sp))
  else none

def applySpread (e : Env) (a clamp : Bool) (qty px : Nat) (w : World) : Option World :=
  let m := w.mkts e.j; let diff := if m.markPrice < px then px - m.markPrice else m.markPrice - px
  if px = 0 ∨ px = m.markPrice then some w
  else if clamp = true ∧ ¬ (diff ≤ m.markPrice * (m.imBps - m.mmBps) / BPS) then none
  else xferCap (if m.markPrice < px then a else !a) (mulDivCeil qty diff POS) w

def chargeFee (e : Env) (b : Bool) (qty : Nat) (w : World) : Option World :=
  let m := w.mkts e.j; let h := (w.pfl b).hdr; let fee := marginReq qty m.markPrice m.tradeFeeBps
  if fee = 0 then some w else if fee ≤ h.capital ∧ fee ≤ w.dex.totalCapital then
    some (((w.put e b { h with capital := h.capital - fee } (w.leg e b)).setMkt e
      { m with rewardAccrued := m.rewardAccrued + fee }).setDex
      { w.dex with totalCapital := w.dex.totalCapital - fee, totalRewards := w.dex.totalRewards + fee })
  else none

def creditLeg (e : Env) (b : Bool) (side raw : Nat) (w : World) : Option World :=
  let l := w.leg e b
  if l.side = 0 ∨ l.side = side then
    let l1 : PureLeg := if l.side = 0 then { l with side := side, entryK := kOf (w.mkts e.j) side } else l
    syncLeg e b (w.put e b (w.pfl b).hdr { l1 with rawBasis := l1.rawBasis + raw })
  else none

def debitLeg (e : Env) (b : Bool) (raw : Nat) (w : World) : Option World :=
  let l := w.leg e b
  if raw ≤ l.rawBasis then syncLeg e b (w.put e b (w.pfl b).hdr
    { l with rawBasis := l.rawBasis - raw, side := if l.rawBasis - raw = 0 then 0 else l.side })
  else none

def freeLeg (e : Env) (b : Bool) (w : World) : Option World :=
  let l := w.leg e b
  if l.side = 0 ∧ l.rawBasis = 0 ∧ l.posPnl = 0 ∧ l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0 then
    some (w.put e b (w.pfl b).hdr ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) else some w

def requireIm (e : Env) (b : Bool) (w : World) : Option World :=
  if imOk e.cur (w.pfl b) = true then some w else none

def openMkt (e : Env) (qty aL aS : Nat) (w : World) : Option World :=
  let m := w.mkts e.j; let oiL := m.oiLong + qty; let oiS := m.oiShort + qty
  let rL := m.rawBasisLong + aL; let rS := m.rawBasisShort + aS
  let adlL := deriveAdl oiL rL; let adlS := deriveAdl oiS rS
  if oiL ≤ m.maxOi ∧ oiS ≤ m.maxOi ∧ mulDivCeil (max oiL oiS) m.markPrice POS ≤ MAXNOT ∧
     rL ≤ MAXRAW ∧ rS ≤ MAXRAW ∧ oiL ≤ rL ∧ oiS ≤ rS ∧
     0 < ((w.leg e true).rawBasis + aL) * adlL / ADL1 ∧ 0 < ((w.leg e false).rawBasis + aS) * adlS / ADL1 then
    some (w.setMkt e { m with oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS,
                              adlLong := adlL, adlShort := adlS })
  else none

def reduceMkt (e : Env) (qty redL redS : Nat) (w : World) : Option World :=
  let m := w.mkts e.j; let oiL := m.oiLong - qty; let oiS := m.oiShort - qty
  let rL := m.rawBasisLong - redL; let rS := m.rawBasisShort - redS
  let adlL := deriveAdl oiL rL; let adlS := deriveAdl oiS rS
  let lL := (w.leg e true).rawBasis; let lS := (w.leg e false).rawBasis
  if qty ≤ m.oiLong ∧ qty ≤ m.oiShort ∧ 0 < redL ∧ 0 < redS ∧ redL ≤ m.rawBasisLong ∧
     redS ≤ m.rawBasisShort ∧ redL ≤ lL ∧ redS ≤ lS ∧ oiL ≤ rL ∧ oiS ≤ rS ∧
     (0 < lL - redL → 0 < (lL - redL) * adlL / ADL1) ∧ (0 < lS - redS → 0 < (lS - redS) * adlS / ADL1) then
    some (w.setMkt e { m with oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS,
                              adlLong := adlL, adlShort := adlS })
  else none

/-! ### `tradeCore` -/

def tcOpenBody (e : Env) (qty px : Nat) : St :=
  settleLeg e true ⟫ settleLeg e false ⟫ applySpread e true true qty px ⟫
    withVal (fun w => (postAdlRawAdd qty (w.mkts e.j).oiLong (w.mkts e.j).rawBasisLong).bind fun aL =>
      (postAdlRawAdd qty (w.mkts e.j).oiShort (w.mkts e.j).rawBasisShort).map fun aS => (aL, aS))
      (fun r => openMkt e qty r.1 r.2 ⟫ chargeFee e true qty ⟫ chargeFee e false qty ⟫
        creditLeg e true 1 r.1 ⟫ creditLeg e false 2 r.2 ⟫ requireIm e true ⟫ requireIm e false)

def tcOpen (e : Env) (qty px : Nat) : St :=
  guardW (fun w => (w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) (tcOpenBody e qty px)

def imAfterClose (e : Env) (px : Nat) (w : World) : Option World :=
  let mark := (w.mkts e.j).markPrice
  if px ≠ 0 ∧ px ≠ mark then (if mark < px then requireIm e false w else requireIm e true w) else some w

def tcCloseBody (e : Env) (qty px : Nat) (aw : Bool) : St :=
  settleLeg e true ⟫ settleLeg e false ⟫
    withVal (fun w => let m := w.mkts e.j
      (sideCapAndRed m.oiLong m.rawBasisLong (w.leg e true).rawBasis qty).bind fun rL =>
      (sideCapAndRed m.oiShort m.rawBasisShort (w.leg e false).rawBasis qty).map fun rS => (rL, rS))
      (fun r => reduceMkt e qty r.1 r.2 ⟫ debitLeg e true r.1 ⟫ debitLeg e false r.2 ⟫
        applySpread e false (!aw) qty px ⟫ imAfterClose e px ⟫ freeLeg e true ⟫ freeLeg e false)

def tcClose (e : Env) (qty px : Nat) (aw : Bool) : St :=
  guardW (fun w => ((w.mkts e.j).status = 0 ∨ (w.mkts e.j).status = 1) ∧
    (w.leg e true).side = 1 ∧ (w.leg e false).side = 2) (tcCloseBody e qty px aw)

def sellerCheck (e : Env) (mode px : Nat) (w : World) : Option World :=
  let mark := (w.mkts e.j).markPrice
  if px ≠ 0 ∧ px ≠ mark ∧ ((mode = 2 ∧ px < mark) ∨ (mode = 3 ∧ mark < px)) then requireIm e true w else some w

def tcHandBody (e : Env) (mode qty px : Nat) : St :=
  settleLeg e true ⟫ settleLeg e false ⟫
    withVal (fun w => let m := w.mkts e.j
      if mode = 2 then sideCapAndRed m.oiLong m.rawBasisLong (w.leg e true).rawBasis qty
      else sideCapAndRed m.oiShort m.rawBasisShort (w.leg e true).rawBasis qty)
      (fun x => guardW (fun w => 0 < (w.leg e true).rawBasis - x →
          0 < ((w.leg e true).rawBasis - x) * adlOf (w.mkts e.j) (if mode = 2 then 1 else 2) / ADL1)
        (debitLeg e true x ⟫ applySpread e (mode = 3) true qty px ⟫ chargeFee e false qty ⟫
          creditLeg e false (if mode = 2 then 1 else 2) x ⟫ requireIm e false ⟫ sellerCheck e mode px ⟫
          freeLeg e true))

def tcHand (e : Env) (mode qty px : Nat) : St :=
  guardW (fun w => let m := w.mkts e.j
    (m.status = 0 ∨ m.status = 1) ∧ (m.status = 0 → oracleFresh m e.cur) ∧
    0 < (if mode = 2 then m.oiLong else m.oiShort) ∧ qty ≤ (if mode = 2 then m.oiLong else m.oiShort) ∧
    (w.leg e true).side = (if mode = 2 then 1 else 2)) (tcHandBody e mode qty px)

def pureTradeCore (e : Env) (mode qty px : Nat) (aw : Bool) (w : World) : Option World :=
  if qty = 0 ∨ ¬ e.j < 8 then none
  else if mode = 0 then tcOpen e qty px w else if mode = 1 then tcClose e qty px aw w
  else if mode = 2 ∨ mode = 3 then tcHand e mode qty px w else none

/-! ### Mode 4, Op 11, Op 23 -/

def legCloseCap (m : PureMarket) (l : PureLeg) (tgt : Nat) : Nat :=
  let oi := if tgt = 1 then m.oiLong else m.oiShort; let raw := if tgt = 1 then m.rawBasisLong else m.rawBasisShort
  if l.side ≠ tgt ∨ l.rawBasis = 0 ∨ oi = 0 ∨ raw = 0 then 0
  else if oi = raw then min l.rawBasis oi else min (l.rawBasis * oi / raw) oi

def hoPlan (e : Env) (rem1 : Nat) (w : World) : Nat × Nat :=
  let m := w.mkts e.j; let remS := legCloseCap m (w.leg e false) 1; let remB := legCloseCap m (w.leg e true) 2
  if 0 < remS then (2, min rem1 remS) else if 0 < remB then (3, min rem1 remB) else (0, 0)

def pureTradeNettedCore (e : Env) (qty px : Nat) (aw : Bool) (w : World) : Option (World × Bool × Bool) :=
  if qty = 0 ∨ ¬ e.j < 8 then none else
    let m := w.mkts e.j
    let cBoth := min qty (min (legCloseCap m (w.leg e true) 2) (legCloseCap m (w.leg e false) 1))
    match (if 0 < cBoth then viaSwap (pureTradeCore e 1 cBoth px aw) w else some w) with
    | none => none
    | some w1 =>
      let rem1 := qty - cBoth; let plan := if 0 < rem1 then hoPlan e rem1 w1 else (0, 0)
      match (if plan.1 = 2 then viaSwap (pureTradeCore e 2 plan.2 px aw) w1
             else if plan.1 = 3 then pureTradeCore e 3 plan.2 px aw w1 else some w1) with
      | none => none
      | some w2 =>
        if 0 < rem1 - plan.2 then (pureTradeCore e 0 (rem1 - plan.2) px aw w2).map (fun w3 => (w3, true, true))
        else some (w2, decide (plan.1 = 2), decide (plan.1 = 3))

def pureOp11Trade (e : Env) (mode qty px : Nat) (w : World) : Option World :=
  if px ≤ MAXPRICE then
    if mode = 4 then (pureTradeNettedCore e qty px true w).map (·.1) else pureTradeCore e mode qty px true w
  else none

structure MatchLeg where
  mode : Nat
  takerIsLong : Bool
  maxQty : Nat
  limitPrice : Nat
  j : Nat
  execPrice : Nat
  fillQty : Nat

def pureOp23MatcherStep (cur : Nat) (w : World) (o : MatchLeg) : Option (World × Bool × Bool) :=
  let buying := (o.mode ≠ 1 ∧ o.takerIsLong = true) ∨ (o.mode = 1 ∧ o.takerIsLong = false)
  if (o.mode = 0 ∨ o.mode = 1 ∨ o.mode = 4) ∧ 0 < o.maxQty ∧
     0 < o.execPrice ∧ o.execPrice ≤ MAXPRICE ∧ 0 < o.fillQty ∧ o.fillQty ≤ o.maxQty ∧
     (o.limitPrice ≠ 0 → (buying → o.execPrice ≤ o.limitPrice) ∧ (¬ buying → o.limitPrice ≤ o.execPrice)) then
    let e : Env := ⟨o.j, cur⟩; let aw := decide (o.limitPrice ≠ 0)
    let w0 := if o.takerIsLong then w else swapW w
    let r := if o.mode = 4 then pureTradeNettedCore e o.fillQty o.execPrice aw w0
      else (pureTradeCore e o.mode o.fillQty o.execPrice aw w0).map
        (fun w' => (w', decide (o.mode = 0), decide (o.mode = 0)))
    r.map (fun t => if o.takerIsLong then t else (swapW t.1, t.2.2, t.2.1))
  else none

def runLegs (cur : Nat) : World → List MatchLeg → Option World
  | w, [] => some w
  | w, o :: os => match pureOp23MatcherStep cur w o with | none => none | some (w', _, _) => runLegs cur w' os

def pureOp23MatcherBatch (cur : Nat) (w : World) (legs : List MatchLeg) : Option World :=
  if 1 ≤ legs.length ∧ legs.length ≤ 8 ∧ (legs.map (·.j)).Nodup then runLegs cur w legs else none

/-! ## Proofs -/

theorem sumR_upd_of_le (f : PureLeg → Nat) (l : Nat → PureLeg) (j : Nat) (x : PureLeg) :
    ∀ n, n ≤ j → sumR f (upd l j x) n = sumR f l n
  | 0, _ => rfl
  | n + 1, h => by simp [sumR, upd, show n ≠ j by omega, sumR_upd_of_le f l j x n (by omega)]

theorem sumR_upd (f : PureLeg → Nat) (l : Nat → PureLeg) (j : Nat) (x : PureLeg) :
    ∀ n, j < n → sumR f (upd l j x) n + f (l j) = sumR f l n + f x
  | 0, h => by omega
  | n + 1, h => by grind [sumR, upd, sumR_upd f l j x n, sumR_upd_of_le f l j x n]

theorem le_sumR (f : PureLeg → Nat) (l : Nat → PureLeg) (j : Nat) : ∀ n, j < n → f (l j) ≤ sumR f l n
  | 0, h => by omega
  | n + 1, h => by
    have := le_sumR f l j n
    grind [sumR]

theorem pflMm_set {p : PurePortfolio} {h' : PurePflHdr} {j : Nat} {x : PureLeg} (hj : j < 8) (hp : pflMmExact p)
    (e1 : h'.totalLockedMm + (p.legs j).lockedMm = p.hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (p.legs j).cachedMm = p.hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (p.legs j).cachedIm = p.hdr.totalIm + x.cachedIm) :
    pflMmExact ⟨h', upd p.legs j x⟩ := by
  have s := fun f => sumR_upd f p.legs j x 8 hj
  have := And.intro (s (·.lockedMm)) (And.intro (s (·.cachedMm)) (s (·.cachedIm)))
  simp only [pflMmExact] at *
  omega

theorem pflMm_le {p : PurePortfolio} {j : Nat} (hj : j < 8) (hp : pflMmExact p) :
    (p.legs j).lockedMm ≤ p.hdr.totalLockedMm ∧ (p.legs j).cachedMm ≤ p.hdr.totalMm ∧
    (p.legs j).cachedIm ≤ p.hdr.totalIm :=
  ⟨hp.1 ▸ le_sumR _ p.legs j 8 hj, hp.2.1 ▸ le_sumR _ p.legs j 8 hj, hp.2.2 ▸ le_sumR _ p.legs j 8 hj⟩

theorem MktInv.solvent {m : PureMarket} (h : MktInv m) : mktPnlSolvent m := by
  obtain ⟨h1, ⟨h2, h3⟩, _⟩ := h; have := Nat.mul_le_mul_left (m.insurance + m.insFronted) h3
  simp only [BPS] at h2; exact ⟨h1, by omega⟩

theorem Settled.congr {m m' : PureMarket} {l : PureLeg} (h1 : m'.kLong = m.kLong) (h2 : m'.kShort = m.kShort) :
    Settled m' l ↔ Settled m l := by simp [Settled, kOf, h1, h2]
theorem upd_same {α : Type} (l : Nat → α) (j : Nat) (x : α) : upd l j x j = x := by simp [upd]
theorem upd_ne {α : Type} (l : Nat → α) {i j : Nat} (x : α) (h : i ≠ j) : upd l j x i = l i := by simp [upd, h]
theorem Inv.leg_settled {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) : ∀ b, Settled (w.mkts e.j) (w.leg e b)
  | false => hw.setB _ hj | true => hw.setA _ hj
theorem Inv.mm_le {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) : ∀ b,
    (w.leg e b).lockedMm ≤ (w.pfl b).hdr.totalLockedMm ∧ (w.leg e b).cachedMm ≤ (w.pfl b).hdr.totalMm ∧
    (w.leg e b).cachedIm ≤ (w.pfl b).hdr.totalIm
  | false => pflMm_le hj hw.mmB | true => pflMm_le hj hw.mmA

theorem setMkt_eq (v : World) (e : Env) : v.setMkt e (v.mkts e.j) = v := by
  cases v; simp only [World.setMkt]; congr; funext i; by_cases h : i = e.j <;> simp [upd, h]

theorem put_setMkt_setDex_self (w : World) (e : Env) (b : Bool) (h' : PurePflHdr) (x : PureLeg) :
    ((w.put e b h' x).setMkt e (w.mkts e.j)).setDex w.dex = w.put e b h' x := by
  have := setMkt_eq (w.put e b h' x) e
  cases b <;> simp_all [World.put, World.setPfl, World.pfl, World.setDex]

structure Core (w : World) : Prop where
  bucket : bucketConserved w.dex
  oi : ∀ i, i < 8 → oiBalanced (w.mkts i)
  mmA : pflMmExact w.pa
  mmB : pflMmExact w.pb

theorem Inv.core {w : World} (hw : Inv w) : Core w := ⟨hw.bucket, fun i hi => (hw.mkt i hi).2.2, hw.mmA, hw.mmB⟩

private def GenInv (full : Bool) (w : World) : Prop :=
  bucketConserved w.dex ∧ (∀ i, i < 8 → oiBalanced (w.mkts i)) ∧ pflMmExact w.pa ∧ pflMmExact w.pb ∧
  (full = true →
    (∀ i, i < 8 → (w.mkts i).totalPosPnl ≤ (w.mkts i).realizedPool + (w.mkts i).insFronted ∧ frontCap (w.mkts i)) ∧
    (∀ i, i < 8 → Settled (w.mkts i) (w.pa.legs i)) ∧ (∀ i, i < 8 → Settled (w.mkts i) (w.pb.legs i)))

private theorem GenInv.of_inv {w : World} (hw : Inv w) : GenInv true w :=
  ⟨hw.bucket, fun i hi => (hw.mkt i hi).2.2, hw.mmA, hw.mmB,
    fun _ => ⟨fun i hi => ⟨(hw.mkt i hi).1, (hw.mkt i hi).2.1⟩, hw.setA, hw.setB⟩⟩
private theorem GenInv.toInv {w : World} (hw : GenInv true w) : Inv w :=
  let hx := hw.2.2.2.2 rfl
  ⟨hw.1, fun i hi => ⟨(hx.1 i hi).1, (hx.1 i hi).2, hw.2.1 i hi⟩, hx.2.1, hx.2.2, hw.2.2.1, hw.2.2.2.1⟩
private theorem GenInv.of_core {w : World} (hw : Core w) : GenInv false w :=
  ⟨hw.bucket, hw.oi, hw.mmA, hw.mmB, fun h => by cases h⟩
private theorem GenInv.toCore {full : Bool} {w : World} (hw : GenInv full w) : Core w :=
  ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩
private theorem gen_swap {full : Bool} {w : World} (hw : GenInv full w) : GenInv full (swapW w) :=
  ⟨hw.1, hw.2.1, hw.2.2.2.1, hw.2.2.1, fun h => let hx := hw.2.2.2.2 h; ⟨hx.1, hx.2.2, hx.2.1⟩⟩

private theorem upd_ok {α : Type} {f : Nat → α} {j : Nat} {x : α} {P : α → Prop}
    (h0 : ∀ i, i < 8 → P (f i)) (hx : P x) : ∀ i, i < 8 → P (upd f j x i) := fun i hi => by
  by_cases hij : i = j <;> simp [upd, hij, hx, h0 i hi]

private theorem gen_setMkt {full : Bool} {w : World} {e : Env} (hj : e.j < 8) (hw : GenInv full w)
    (m' : PureMarket) (hO : oiBalanced m')
    (hM : full = true → m'.totalPosPnl ≤ m'.realizedPool + m'.insFronted ∧ frontCap m')
    (hk1 : full = true → m'.kLong = (w.mkts e.j).kLong) (hk2 : full = true → m'.kShort = (w.mkts e.j).kShort) :
    GenInv full (w.setMkt e m') := by
  refine ⟨hw.1, upd_ok (j := e.j) hw.2.1 hO, hw.2.2.1, hw.2.2.2.1, fun hf => ?_⟩
  have hx := hw.2.2.2.2 hf; have hc := fun l => Settled.congr (l := l) (hk1 hf) (hk2 hf)
  exact ⟨upd_ok (j := e.j) (P := fun m => m.totalPosPnl ≤ m.realizedPool + m.insFronted ∧ frontCap m) hx.1 (hM hf),
    fun i hi => by by_cases hij : i = e.j <;> simp [World.setMkt, upd, hij, hc, hx.2.1 _ hj, hx.2.1 i hi],
    fun i hi => by by_cases hij : i = e.j <;> simp [World.setMkt, upd, hij, hc, hx.2.2 _ hj, hx.2.2 i hi]⟩

private theorem gen_put {full : Bool} {w : World} {e : Env} (hj : e.j < 8) (hw : GenInv full w) (b : Bool)
    (d' : PureDex) (m' : PureMarket) (h' : PurePflHdr) (x : PureLeg)
    (hB : bucketConserved d') (hO : oiBalanced m')
    (hM : full = true → m'.totalPosPnl ≤ m'.realizedPool + m'.insFronted ∧ frontCap m')
    (hk1 : full = true → m'.kLong = (w.mkts e.j).kLong) (hk2 : full = true → m'.kShort = (w.mkts e.j).kShort)
    (hS : full = true → Settled m' x)
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) :
    GenInv full (((w.put e b h' x).setMkt e m').setDex d') := by
  have hx := hw.2.2.2.2
  have hc := fun hf l => Settled.congr (l := l) (hk1 hf) (hk2 hf)
  have hm := fun hf => upd_ok (j := e.j) (P := fun m => m.totalPosPnl ≤ m.realizedPool + m.insFronted ∧ frontCap m)
    (hx hf).1 (hM hf)
  cases b
  case' false => refine ⟨hB, upd_ok (j := e.j) hw.2.1 hO, hw.2.2.1, pflMm_set hj hw.2.2.2.1 e1 e2 e3,
    fun hf => ⟨hm hf, fun i hi => ?_, fun i hi => ?_⟩⟩
  case' true => refine ⟨hB, upd_ok (j := e.j) hw.2.1 hO, pflMm_set hj hw.2.2.1 e1 e2 e3, hw.2.2.2.1,
    fun hf => ⟨hm hf, fun i hi => ?_, fun i hi => ?_⟩⟩
  all_goals by_cases hij : i = e.j
  all_goals simp [World.put, World.setPfl, World.setMkt, World.setDex, World.pfl, upd, hij, hc hf, (hc hf x).1 (hS hf),
    (hx hf).2.1 i hi, (hx hf).2.2 i hi, (hx hf).2.1 _ hj, (hx hf).2.2 _ hj]

private theorem gen_put0 {full : Bool} {w : World} {e : Env} (hj : e.j < 8) (hw : GenInv full w) (b : Bool)
    (h' : PurePflHdr) (x : PureLeg) (hS : full = true → Settled (w.mkts e.j) x)
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) : GenInv full (w.put e b h' x) := by
  have h := gen_put hj hw b w.dex (w.mkts e.j) h' x hw.1 (hw.2.1 _ hj) (fun hf => (hw.2.2.2.2 hf).1 _ hj)
    (fun _ => rfl) (fun _ => rfl) hS e1 e2 e3
  rwa [put_setMkt_setDex_self] at h

theorem inv_put {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (b : Bool) (d' : PureDex)
    (m' : PureMarket) (h' : PurePflHdr) (x : PureLeg) (hB : bucketConserved d') (hM : MktInv m')
    (hk1 : m'.kLong = (w.mkts e.j).kLong) (hk2 : m'.kShort = (w.mkts e.j).kShort) (hS : Settled m' x)
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) :
    Inv (((w.put e b h' x).setMkt e m').setDex d') :=
  (gen_put hj (GenInv.of_inv hw) b d' m' h' x hB hM.2.2 (fun _ => ⟨hM.1, hM.2.1⟩) (fun _ => hk1) (fun _ => hk2)
    (fun _ => hS) e1 e2 e3).toInv

theorem inv_put0 {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (b : Bool) (h' : PurePflHdr)
    (x : PureLeg) (hS : Settled (w.mkts e.j) x)
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) : Inv (w.put e b h' x) :=
  (gen_put0 hj (GenInv.of_inv hw) b h' x (fun _ => hS) e1 e2 e3).toInv

theorem inv_setCap {w : World} (hw : Inv w) (b : Bool) (c : Nat) : Inv (w.setCap b c) := by
  cases b <;> exact ⟨hw.bucket, hw.mkt, hw.setA, hw.setB, hw.mmA, hw.mmB⟩
theorem inv_setMkt {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (m' : PureMarket)
    (hM : MktInv m') (hk1 : m'.kLong = (w.mkts e.j).kLong) (hk2 : m'.kShort = (w.mkts e.j).kShort) :
    Inv (w.setMkt e m') :=
  (gen_setMkt hj (GenInv.of_inv hw) m' hM.2.2 (fun _ => ⟨hM.1, hM.2.1⟩) (fun _ => hk1) (fun _ => hk2)).toInv
theorem inv_swap {w : World} (hw : Inv w) : Inv (swapW w) := ⟨hw.bucket, hw.mkt, hw.setB, hw.setA, hw.mmB, hw.mmA⟩
theorem core_swap {w : World} (hw : Core w) : Core (swapW w) := ⟨hw.bucket, hw.oi, hw.mmB, hw.mmA⟩

theorem core_put {w : World} {e : Env} (hj : e.j < 8) (hw : Core w) (b : Bool) (d' : PureDex)
    (m' : PureMarket) (h' : PurePflHdr) (x : PureLeg) (hB : bucketConserved d') (hO : oiBalanced m')
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) :
    Core (((w.put e b h' x).setMkt e m').setDex d') :=
  (gen_put hj (GenInv.of_core hw) b d' m' h' x hB hO (fun h => by cases h)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) e1 e2 e3).toCore

theorem core_put0 {w : World} {e : Env} (hj : e.j < 8) (hw : Core w) (b : Bool) (h' : PurePflHdr) (x : PureLeg)
    (e1 : h'.totalLockedMm + (w.leg e b).lockedMm = (w.pfl b).hdr.totalLockedMm + x.lockedMm)
    (e2 : h'.totalMm + (w.leg e b).cachedMm = (w.pfl b).hdr.totalMm + x.cachedMm)
    (e3 : h'.totalIm + (w.leg e b).cachedIm = (w.pfl b).hdr.totalIm + x.cachedIm) : Core (w.put e b h' x) :=
  (gen_put0 hj (GenInv.of_core hw) b h' x (fun h => by cases h) e1 e2 e3).toCore

theorem core_setCap {w : World} (hw : Core w) (b : Bool) (c : Nat) : Core (w.setCap b c) := by
  cases b <;> exact ⟨hw.bucket, hw.oi, hw.mmA, hw.mmB⟩
theorem core_setMkt {w : World} {e : Env} (m' : PureMarket) (hO : oiBalanced m') (hw : Core w) : Core (w.setMkt e m') :=
  ⟨hw.bucket, fun i hi => by by_cases hij : i = e.j <;> simp [World.setMkt, upd, hij, hO, hw.oi i hi], hw.mmA, hw.mmB⟩
theorem Core.mm_le {w : World} {e : Env} (hj : e.j < 8) (hw : Core w) (b : Bool) :
    (w.leg e b).lockedMm ≤ (w.pfl b).hdr.totalLockedMm ∧ (w.leg e b).cachedMm ≤ (w.pfl b).hdr.totalMm ∧
    (w.leg e b).cachedIm ≤ (w.pfl b).hdr.totalIm := Bool.rec (pflMm_le hj hw.mmB) (pflMm_le hj hw.mmA) b

/-! ### Stage combinators -/

theorem kc_some {f g : St} {w w' : World} (h : (f ⟫ g) w = some w') : ∃ w1, f w = some w1 ∧ g w1 = some w' := by
  unfold kc at h; cases hf : f w with | none => simp [hf] at h | some w1 => rw [hf] at h; exact ⟨w1, rfl, h⟩

def PresP (P : World → Prop) (e : Env) (f : St) : Prop := e.j < 8 → ∀ w w', P w → f w = some w' → P w'
abbrev Pres (e : Env) (f : St) : Prop := PresP Inv e f
abbrev PresC (e : Env) (f : St) : Prop := PresP Core e f
def Post (f : St) (P : World → Prop) : Prop := ∀ w w', f w = some w' → P w'

theorem PresP.kc {P : World → Prop} {e : Env} {f g : St} (hf : PresP P e f) (hg : PresP P e g) :
    PresP P e (f ⟫ g) := fun hj _ _ hw h => let ⟨w1, h1, h2⟩ := kc_some h; hg hj w1 _ (hf hj _ w1 hw h1) h2
theorem PresP.withVal {P : World → Prop} {α : Type} {e : Env} {v : World → Option α} {g : α → St}
    (hg : ∀ a, PresP P e (g a)) : PresP P e (withVal v g) := fun hj w w' hw h => by
  simp only [PureTradeCore.withVal, Option.bind_eq_some_iff] at h; obtain ⟨a, _, h2⟩ := h; exact hg a hj w w' hw h2
theorem PresP.guardW {P : World → Prop} {e : Env} {c : World → Prop} [∀ w, Decidable (c w)] {f : St}
    (hf : PresP P e f) : PresP P e (guardW c f) := fun hj w w' hw h => by
  simp only [PureTradeCore.guardW] at h; split at h; exact hf hj w w' hw h; cases h
theorem PresP.viaSwap {P : World → Prop} {e : Env} {f : St} (hs : ∀ w, P w → P (swapW w))
    (hf : PresP P e f) : PresP P e (viaSwap f) := fun hj w w' hw h => by
  simp only [PureTradeCore.viaSwap, Option.map_eq_some_iff] at h
  obtain ⟨w1, h1, rfl⟩ := h; exact hs _ (hf hj _ w1 (hs _ hw) h1)

theorem Pres.kc {e : Env} {f g : St} (hf : Pres e f) (hg : Pres e g) : Pres e (f ⟫ g) := PresP.kc hf hg
theorem Pres.withVal {α : Type} {e : Env} {v : World → Option α} {g : α → St}
    (hg : ∀ a, Pres e (g a)) : Pres e (withVal v g) := PresP.withVal hg
theorem Pres.guardW {e : Env} {c : World → Prop} [∀ w, Decidable (c w)] {f : St} (hf : Pres e f) :
    Pres e (guardW c f) := PresP.guardW hf
theorem Pres.viaSwap {e : Env} {f : St} (hf : Pres e f) : Pres e (viaSwap f) := PresP.viaSwap (fun _ => inv_swap) hf
theorem PresC.kc {e : Env} {f g : St} (hf : PresC e f) (hg : PresC e g) : PresC e (f ⟫ g) := PresP.kc hf hg
theorem PresC.withVal {α : Type} {e : Env} {v : World → Option α} {g : α → St}
    (hg : ∀ a, PresC e (g a)) : PresC e (withVal v g) := PresP.withVal hg
theorem PresC.guardW {e : Env} {c : World → Prop} [∀ w, Decidable (c w)] {f : St} (hf : PresC e f) :
    PresC e (guardW c f) := PresP.guardW hf

theorem Post.kc {f g : St} {Q P : World → Prop} (hf : Post f Q)
    (hg : ∀ w w', Q w → g w = some w' → P w') : Post (f ⟫ g) P := fun w w' h =>
  let ⟨w1, h1, h2⟩ := kc_some h; hg w1 w' (hf w w1 h1) h2
theorem Post.kc_right {f g : St} {P : World → Prop} (hg : Post g P) : Post (f ⟫ g) P :=
  Post.kc (Q := fun _ => True) (fun _ _ _ => trivial) (fun w w' _ h => hg w w' h)
theorem Post.withVal {α : Type} {v : World → Option α} {g : α → St} {P : World → Prop}
    (hg : ∀ a, Post (g a) P) : Post (withVal v g) P := fun w w' h => by
  simp only [PureTradeCore.withVal, Option.bind_eq_some_iff] at h; obtain ⟨a, _, h2⟩ := h; exact hg a w w' h2
theorem Post.guardW {c : World → Prop} [∀ w, Decidable (c w)] {f : St} {P : World → Prop}
    (hf : Post f P) : Post (guardW c f) P := fun w w' h => by
  simp only [PureTradeCore.guardW] at h; split at h; exact hf w w' h; cases h

theorem ifP {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ifN {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]
private theorem pres_of_gen {e : Env} {f : St} (hg : ∀ full, PresP (GenInv full) e f) : Pres e f :=
  fun hj _ _ hw h => (hg true hj _ _ (GenInv.of_inv hw) h).toInv
private theorem presC_of_gen {e : Env} {f : St} (hg : ∀ full, PresP (GenInv full) e f) : PresC e f :=
  fun hj _ _ hw h => (hg false hj _ _ (GenInv.of_core hw) h).toCore
private theorem gen_settled {w : World} {e : Env} (hj : e.j < 8) (hw : GenInv true w) (b : Bool) :
    Settled (w.mkts e.j) (w.leg e b) := hw.toInv.leg_settled hj b

/-! ### Stage preservation -/

theorem settleK_id {e : Env} (b : Bool) {w : World} (hj : e.j < 8) (hw : Inv w) : settleK e b w = some w := by
  unfold settleK
  grind [Settled, hw.leg_settled hj b]

theorem settleK_pres (e : Env) (b : Bool) : Pres e (settleK e b) := fun hj _ _ hw h => by
  rw [settleK_id b hj hw] at h; cases h; exact hw
theorem lossSplit_spec (loss pnl cap lock : Nat) :
    (lossSplit loss pnl cap lock).burn ≤ pnl ∧ (lossSplit loss pnl cap lock).freeDeb ≤ cap ∧
    (lossSplit loss pnl cap lock).lockDeb ≤ lock := by simp only [lossSplit]; omega

theorem settleLoss_core (e : Env) (b : Bool) (kS loss : Nat) : PresC e (settleLoss e b kS loss) := by
  intro hj w w' hw h; unfold settleLoss at h; dsimp only at h
  have hs := lossSplit_spec loss (w.leg e b).posPnl (w.pfl b).hdr.capital (w.leg e b).lockedMm
  obtain ⟨_, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp (Option.ite_none_left_eq_some.mp h).2
  exact core_put hj hw b _ _ _ _ (by grind [bucketConserved, hw.bucket]) (hw.oi _ hj) (by grind) rfl rfl

theorem settleK_core (e : Env) (b : Bool) : PresC e (settleK e b) := by
  intro hj w w' hw h; unfold settleK at h; dsimp only at h; split at h
  · cases h; exact hw
  · split at h
    · cases h; exact core_put hj hw b _ _ _ _ hw.bucket (hw.oi _ hj) (by dsimp only) (by dsimp only) (by dsimp only)
    · split at h; exact settleLoss_core e b _ _ hj w w' hw h; cases h; exact hw

private theorem settleK_gen (full : Bool) (e : Env) (b : Bool) : PresP (GenInv full) e (settleK e b) :=
  full.rec (fun hj w w' hw h => GenInv.of_core (settleK_core e b hj w w' hw.toCore h))
    fun hj w w' hw h => GenInv.of_inv (settleK_pres e b hj w w' hw.toInv h)

private theorem syncLeg_gen (full : Bool) (e : Env) (b : Bool) : PresP (GenInv full) e (syncLeg e b) := by
  intro hj w w' hw h
  have hmm := hw.toCore.mm_le hj b
  unfold syncLeg at h
  simp only [hmm.2.1, hmm.2.2, ↓reduceIte] at h
  repeat' split at h
  all_goals cases h
  all_goals exact gen_put0 hj hw b _ _ (fun hf => gen_settled hj (hf ▸ hw) b) (by grind) (by grind) (by grind)

theorem syncLeg_pres (e : Env) (b : Bool) : Pres e (syncLeg e b) := pres_of_gen (fun f => syncLeg_gen f e b)
theorem syncLeg_core (e : Env) (b : Bool) : PresC e (syncLeg e b) := presC_of_gen (fun f => syncLeg_gen f e b)

theorem front_arith (I F bps R T pp : Nat) (hfc : F * BPS ≤ (I + F) * bps)
    (hT : T ≤ R + (if F < (I + F) * bps / BPS then min ((I + F) * bps / BPS - F) I else 0)) (hpp : pp ≤ T) :
    (F + (pp - min pp R)) * BPS ≤ (I + F) * bps := by
  grind

private theorem gen_pay {full : Bool} {w : World} {e : Env} (hj : e.j < 8) (hw : GenInv full w) (b : Bool)
    (pp fromR fromIns : Nat) (hp : pp = fromR + fromIns)
    (h1 : full = true → fromR ≤ (w.mkts e.j).realizedPool) (h2 : fromR ≤ w.dex.totalResidual)
    (h3 : full = true → fromIns ≤ (w.mkts e.j).insurance) (h4 : fromIns ≤ w.dex.totalInsurance)
    (h5 : full = true → pp ≤ (w.mkts e.j).totalPosPnl)
    (hcap : full = true → ((w.mkts e.j).insFronted + fromIns) * BPS ≤
      ((w.mkts e.j).insurance + (w.mkts e.j).insFronted) * (w.mkts e.j).maxFrontBps) :
    GenInv full (payWinner e b pp fromR fromIns w) := by
  have hB := hw.1; unfold payWinner; dsimp only
  refine gen_put hj hw b _ _ _ _ ?_ (hw.2.1 _ hj)
    (fun hf => ?_) (fun _ => rfl) (fun _ => rfl) (fun hf => gen_settled hj (hf ▸ hw) b) rfl rfl rfl
  · grind [bucketConserved]
  have hm := (hw.2.2.2.2 hf).1 _ hj
  grind [frontCap]

theorem inv_pay {w : World} {e : Env} (hj : e.j < 8) (hw : Inv w) (b : Bool) (pp fromR fromIns : Nat)
    (hp : pp = fromR + fromIns) (h1 : fromR ≤ (w.mkts e.j).realizedPool) (h2 : fromR ≤ w.dex.totalResidual)
    (h3 : fromIns ≤ (w.mkts e.j).insurance) (h4 : fromIns ≤ w.dex.totalInsurance) (h5 : pp ≤ (w.mkts e.j).totalPosPnl)
    (hcap : ((w.mkts e.j).insFronted + fromIns) * BPS ≤
      ((w.mkts e.j).insurance + (w.mkts e.j).insFronted) * (w.mkts e.j).maxFrontBps) :
    Inv (payWinner e b pp fromR fromIns w) :=
  (gen_pay hj (GenInv.of_inv hw) b pp fromR fromIns hp (fun _ => h1) h2 (fun _ => h3) h4 (fun _ => h5)
    (fun _ => hcap)).toInv

theorem core_pay {w : World} {e : Env} (hj : e.j < 8) (hw : Core w) (b : Bool) (pp fromR fromIns : Nat)
    (hp : pp = fromR + fromIns) (h2 : fromR ≤ w.dex.totalResidual) (h4 : fromIns ≤ w.dex.totalInsurance) :
    Core (payWinner e b pp fromR fromIns w) :=
  (gen_pay hj (GenInv.of_core hw) b pp fromR fromIns hp (fun h => by cases h) h2 (fun h => by cases h) h4
    (fun h => by cases h) (fun h => by cases h)).toCore

private theorem realizeLeg_gen (full : Bool) (e : Env) (b : Bool) : PresP (GenInv full) e (realizeLeg e b) := by
  intro hj w w' hw h
  unfold realizeLeg at h
  dsimp only at h
  have hc := fun hf => ((hw.2.2.2.2 hf).1 _ hj).2
  generalize hav : ite ((w.mkts e.j).insFronted < _) _ _ = av at h
  repeat' split at h
  all_goals cases h
  all_goals first | exact hw | exact gen_pay hj hw b _ _ _ (by grind) (fun _ => by grind) (by grind) (fun _ => by grind)
                                  (by grind) (fun _ => by grind) fun hf => by grind [frontCap]

theorem realizeLeg_pres (e : Env) (b : Bool) : Pres e (realizeLeg e b) := pres_of_gen (fun f => realizeLeg_gen f e b)
theorem realizeLeg_core (e : Env) (b : Bool) : PresC e (realizeLeg e b) := presC_of_gen (fun f => realizeLeg_gen f e b)

theorem requireIm_some {e : Env} {b : Bool} {w w' : World} (h : requireIm e b w = some w') :
    w' = w ∧ imOk e.cur (w.pfl b) = true := by
  unfold requireIm at h; split at h; cases h; exact ⟨rfl, by assumption⟩; cases h

private theorem requireIm_gen (full : Bool) (e : Env) (b : Bool) : PresP (GenInv full) e (requireIm e b) :=
  fun _ _ _ hw h => (requireIm_some h).1 ▸ hw
theorem requireIm_pres (e : Env) (b : Bool) : Pres e (requireIm e b) := pres_of_gen (fun f => requireIm_gen f e b)
theorem requireIm_core (e : Env) (b : Bool) : PresC e (requireIm e b) := presC_of_gen (fun f => requireIm_gen f e b)

private theorem chargeFee_gen (full : Bool) (e : Env) (b : Bool) (qty : Nat) :
    PresP (GenInv full) e (chargeFee e b qty) := by
  intro hj w w' hw h; unfold chargeFee at h; dsimp only at h; split at h
  · cases h; exact hw
  · obtain ⟨_, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    exact gen_put hj hw b _ _ _ _ (by grind [bucketConserved, hw.1]) (hw.2.1 _ hj) (fun hf => (hw.2.2.2.2 hf).1 _ hj)
      (fun _ => rfl) (fun _ => rfl) (fun hf => gen_settled hj (hf ▸ hw) b) rfl rfl rfl

theorem chargeFee_pres (e : Env) (b : Bool) (qty : Nat) : Pres e (chargeFee e b qty) :=
  pres_of_gen (fun f => chargeFee_gen f e b qty)
theorem chargeFee_core (e : Env) (b : Bool) (qty : Nat) : PresC e (chargeFee e b qty) :=
  presC_of_gen (fun f => chargeFee_gen f e b qty)

private theorem creditLeg_gen (full : Bool) (e : Env) (b : Bool) (side raw : Nat) :
    PresP (GenInv full) e (creditLeg e b side raw) := fun hj w w' hw h => by
  refine syncLeg_gen full e b hj _ w' ?_ (Option.ite_none_right_eq_some.mp h).2
  split <;> exact gen_put0 hj hw b _ _ (fun hf => by grind [Settled, gen_settled hj (hf ▸ hw) b]) rfl rfl rfl

theorem creditLeg_pres (e : Env) (b : Bool) (side raw : Nat) : Pres e (creditLeg e b side raw) :=
  pres_of_gen (fun f => creditLeg_gen f e b side raw)
theorem creditLeg_core (e : Env) (b : Bool) (side raw : Nat) : PresC e (creditLeg e b side raw) :=
  presC_of_gen (fun f => creditLeg_gen f e b side raw)

private theorem debitLeg_gen (full : Bool) (e : Env) (b : Bool) (raw : Nat) :
    PresP (GenInv full) e (debitLeg e b raw) := fun hj w w' hw h => by
  refine syncLeg_gen full e b hj _ w' ?_ (Option.ite_none_right_eq_some.mp h).2
  exact gen_put0 hj hw b _ _ (fun hf => by grind [Settled, gen_settled hj (hf ▸ hw) b]) rfl rfl rfl

theorem debitLeg_pres (e : Env) (b : Bool) (raw : Nat) : Pres e (debitLeg e b raw) :=
  pres_of_gen (fun f => debitLeg_gen f e b raw)
theorem debitLeg_core (e : Env) (b : Bool) (raw : Nat) : PresC e (debitLeg e b raw) :=
  presC_of_gen (fun f => debitLeg_gen f e b raw)

private theorem freeLeg_gen (full : Bool) (e : Env) (b : Bool) : PresP (GenInv full) e (freeLeg e b) := by
  intro hj w w' hw h; unfold freeLeg at h; dsimp only at h; split at h
  · exact Option.some.inj h ▸ gen_put0 hj hw b _ _ (fun _ => Or.inl rfl) (by grind) (by grind) (by grind)
  · cases h; exact hw

theorem freeLeg_pres (e : Env) (b : Bool) : Pres e (freeLeg e b) := pres_of_gen (fun f => freeLeg_gen f e b)
theorem freeLeg_core (e : Env) (b : Bool) : PresC e (freeLeg e b) := presC_of_gen (fun f => freeLeg_gen f e b)

private theorem openMkt_gen (full : Bool) (e : Env) (qty aL aS : Nat) :
    PresP (GenInv full) e (openMkt e qty aL aS) := by
  intro hj w w' hw h
  obtain ⟨_, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
  exact gen_setMkt hj hw _ (by grind [oiBalanced, hw.2.1 _ hj]) (hw.2.2.2.2 · |>.1 _ hj) (fun _ => rfl) fun _ => rfl

theorem openMkt_pres (e : Env) (qty aL aS : Nat) : Pres e (openMkt e qty aL aS) :=
  pres_of_gen (fun f => openMkt_gen f e qty aL aS)
theorem openMkt_core (e : Env) (qty aL aS : Nat) : PresC e (openMkt e qty aL aS) :=
  presC_of_gen (fun f => openMkt_gen f e qty aL aS)

private theorem reduceMkt_gen (full : Bool) (e : Env) (qty rL rS : Nat) :
    PresP (GenInv full) e (reduceMkt e qty rL rS) := by
  intro hj w w' hw h
  obtain ⟨_, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
  exact gen_setMkt hj hw _ (by grind [oiBalanced, hw.2.1 _ hj]) (hw.2.2.2.2 · |>.1 _ hj) (fun _ => rfl) fun _ => rfl

theorem reduceMkt_pres (e : Env) (qty rL rS : Nat) : Pres e (reduceMkt e qty rL rS) :=
  pres_of_gen (fun f => reduceMkt_gen f e qty rL rS)
theorem reduceMkt_core (e : Env) (qty rL rS : Nat) : PresC e (reduceMkt e qty rL rS) :=
  presC_of_gen (fun f => reduceMkt_gen f e qty rL rS)

private theorem xferCap_gen (full : Bool) (e : Env) (payer : Bool) (sp : Nat) :
    PresP (GenInv full) e (xferCap payer sp) := by
  intro _ w w' hw h; unfold xferCap at h; split at h
  · cases h; exact hw
  · exact Option.some.inj (Option.ite_none_right_eq_some.mp h).2 ▸ by cases payer <;> exact hw

theorem xferCap_pres (e : Env) (payer : Bool) (sp : Nat) : Pres e (xferCap payer sp) :=
  pres_of_gen (fun f => xferCap_gen f e payer sp)
theorem xferCap_core (e : Env) (payer : Bool) (sp : Nat) : PresC e (xferCap payer sp) :=
  presC_of_gen (fun f => xferCap_gen f e payer sp)

private theorem applySpread_gen (full : Bool) (e : Env) (a clamp : Bool) (qty px : Nat) :
    PresP (GenInv full) e (applySpread e a clamp qty px) := by
  intro hj w w' hw h; unfold applySpread at h; dsimp only at h; split at h
  · cases h; exact hw
  · exact xferCap_gen full e _ _ hj w w' hw (Option.ite_none_left_eq_some.mp h).2

theorem applySpread_pres (e : Env) (a clamp : Bool) (qty px : Nat) : Pres e (applySpread e a clamp qty px) :=
  pres_of_gen (fun f => applySpread_gen f e a clamp qty px)
theorem applySpread_core (e : Env) (a clamp : Bool) (qty px : Nat) : PresC e (applySpread e a clamp qty px) :=
  presC_of_gen (fun f => applySpread_gen f e a clamp qty px)

theorem sellerCheck_eq {e : Env} {mode px : Nat} {w w' : World} (h : sellerCheck e mode px w = some w') : w' = w := by
  unfold sellerCheck at h; dsimp only at h; split at h; exact (requireIm_some h).1; cases h; rfl
private theorem sellerCheck_gen (full : Bool) (e : Env) (mode px : Nat) :
    PresP (GenInv full) e (sellerCheck e mode px) := fun _ _ _ hw h => sellerCheck_eq h ▸ hw

theorem sellerCheck_pres (e : Env) (mode px : Nat) : Pres e (sellerCheck e mode px) :=
  pres_of_gen (fun f => sellerCheck_gen f e mode px)
theorem sellerCheck_core (e : Env) (mode px : Nat) : PresC e (sellerCheck e mode px) :=
  presC_of_gen (fun f => sellerCheck_gen f e mode px)

private theorem imAfterClose_gen (full : Bool) (e : Env) (px : Nat) : PresP (GenInv full) e (imAfterClose e px) := by
  intro hj w w' hw h; unfold imAfterClose at h; dsimp only at h; split at h
  · split at h; exact requireIm_gen full e false hj w w' hw h; exact requireIm_gen full e true hj w w' hw h
  · cases h; exact hw

theorem imAfterClose_pres (e : Env) (px : Nat) : Pres e (imAfterClose e px) :=
  pres_of_gen (fun f => imAfterClose_gen f e px)
theorem imAfterClose_core (e : Env) (px : Nat) : PresC e (imAfterClose e px) :=
  presC_of_gen (fun f => imAfterClose_gen f e px)

local macro "pres_auto" : tactic => `(tactic| repeat' first
  | apply settleK_gen | apply realizeLeg_gen | apply syncLeg_gen | apply applySpread_gen | apply openMkt_gen
  | apply chargeFee_gen | apply creditLeg_gen | apply requireIm_gen | apply reduceMkt_gen | apply debitLeg_gen
  | apply imAfterClose_gen | apply freeLeg_gen | apply sellerCheck_gen | apply PresP.kc | apply PresP.withVal
  | apply PresP.guardW | intro _)

theorem settleLeg_core (e : Env) (b : Bool) : PresC e (settleLeg e b) := presC_of_gen fun _ => by pres_auto
theorem settleLeg_pres (e : Env) (b : Bool) : Pres e (settleLeg e b) := pres_of_gen fun _ => by pres_auto

theorem tcOpenBody_pres (e : Env) (qty px : Nat) : Pres e (tcOpenBody e qty px) :=
  pres_of_gen fun _ => by pres_auto
theorem tcCloseBody_pres (e : Env) (qty px : Nat) (aw : Bool) : Pres e (tcCloseBody e qty px aw) :=
  pres_of_gen fun _ => by pres_auto
theorem tcHandBody_pres (e : Env) (mode qty px : Nat) : Pres e (tcHandBody e mode qty px) :=
  pres_of_gen fun _ => by pres_auto

private theorem tradeCore_gen (full : Bool) (e : Env) (mode qty px : Nat) (aw : Bool) :
    PresP (GenInv full) e (pureTradeCore e mode qty px aw) := by
  intro hj w w' hw h
  unfold pureTradeCore at h
  repeat' split at h
  all_goals first | cases h | exact PresP.guardW (by pres_auto) hj w w' hw h

theorem pureTradeCore_core (e : Env) (mode qty px : Nat) (aw : Bool) : PresC e (pureTradeCore e mode qty px aw) :=
  presC_of_gen (fun f => tradeCore_gen f e mode qty px aw)
theorem pureTradeCore_pres (e : Env) (mode qty px : Nat) (aw : Bool) : Pres e (pureTradeCore e mode qty px aw) :=
  pres_of_gen (fun f => tradeCore_gen f e mode qty px aw)

/-! ### IM enforcement at execution time -/

theorem requireIm_post (e : Env) (b : Bool) : Post (requireIm e b) (fun w => imOk e.cur (w.pfl b) = true) :=
  fun _ _ h => (requireIm_some h).1 ▸ (requireIm_some h).2

theorem tcOpenBody_im (e : Env) (qty px : Nat) :
    Post (tcOpenBody e qty px) (fun w => imOk e.cur w.pa = true ∧ imOk e.cur w.pb = true) :=
  Post.kc_right (Post.kc_right (Post.kc_right (Post.withVal fun _ =>
    Post.kc_right (Post.kc_right (Post.kc_right (Post.kc_right (Post.kc_right
      (Post.kc (requireIm_post e true) fun _ _ hQ h =>
        ⟨(requireIm_some h).1 ▸ by simpa [World.pfl] using hQ,
         (requireIm_some h).1 ▸ by simpa [World.pfl] using (requireIm_some h).2⟩))))))))

theorem freeLeg_true_pb {e : Env} {w w' : World} (h : freeLeg e true w = some w') : w'.pb = w.pb := by
  unfold freeLeg at h; dsimp only at h; split at h <;> cases h <;> rfl

theorem tcHandBody_im (e : Env) (mode qty px : Nat) :
    Post (tcHandBody e mode qty px) (fun w => imOk e.cur w.pb = true) :=
  Post.kc_right (Post.kc_right (Post.withVal fun _ => Post.guardW
    (Post.kc_right (Post.kc_right (Post.kc_right (Post.kc_right
      (Post.kc (requireIm_post e false) fun _ _ hQ h => by
        obtain ⟨_, h1, h2⟩ := kc_some h; obtain rfl := sellerCheck_eq h1
        simpa [World.pfl, freeLeg_true_pb h2] using hQ)))))))

theorem pureTradeCore_mode0_im {e : Env} {qty px : Nat} {aw : Bool} {w w' : World}
    (h : pureTradeCore e 0 qty px aw w = some w') : imOk e.cur w'.pa = true ∧ imOk e.cur w'.pb = true :=
  Post.guardW (tcOpenBody_im e qty px) w w' ((ifP rfl).symm.trans (Option.ite_none_left_eq_some.mp h).2)

theorem pureTradeCore_hand_im {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hm : mode = 2 ∨ mode = 3) (h : pureTradeCore e mode qty px aw w = some w') : imOk e.cur w'.pb = true := by
  unfold pureTradeCore at h
  repeat' split at h
  all_goals first | omega | exact Post.guardW (tcHandBody_im e mode qty px) w w' h | cases h

structure PGood (P : World → Prop) : Prop where
  swap : ∀ w, P w → P (swapW w)
  core : ∀ (e : Env) (m q px : Nat) (aw : Bool), PresP P e (pureTradeCore e m q px aw)

theorem PGood.inv : PGood Inv := ⟨fun _ => inv_swap, pureTradeCore_pres⟩
theorem PGood.core' : PGood Core := ⟨fun _ => core_swap, pureTradeCore_core⟩
theorem PGood.triv : PGood (fun _ => True) := ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩

theorem ite_pres {P : World → Prop} {c : Prop} [Decidable c] {f : St} {w w1 : World} (hw : P w)
    (hf : ∀ w1, f w = some w1 → P w1) (h : (if c then f w else some w) = some w1) : P w1 := by
  split at h; exact hf w1 h; cases h; exact hw

theorem step2_gen {P : World → Prop} (G : PGood P) {e : Env} {p1 q px : Nat} {aw : Bool} {w1 w2 : World}
    (hj : e.j < 8) (hI : P w1)
    (h : (if p1 = 2 then viaSwap (pureTradeCore e 2 q px aw) w1
          else if p1 = 3 then pureTradeCore e 3 q px aw w1 else some w1) = some w2) :
    P w2 ∧ (p1 = 2 → imOk e.cur w2.pa = true) ∧ (p1 = 3 → imOk e.cur w2.pb = true) := by
  split at h
  · simp only [viaSwap, Option.map_eq_some_iff] at h; obtain ⟨w2', h1, rfl⟩ := h
    exact ⟨G.swap _ (G.core e 2 q px aw hj _ w2' (G.swap _ hI) h1),
      fun _ => pureTradeCore_hand_im (Or.inl rfl) h1, fun h3 => by omega⟩
  · split at h
    · exact ⟨G.core e 3 q px aw hj _ w2 hI h, fun h4 => by omega, fun _ => pureTradeCore_hand_im (Or.inr rfl) h⟩
    · cases h; exact ⟨hI, fun h4 => absurd h4 (by assumption), fun h4 => absurd h4 (by assumption)⟩

theorem netted_gen {P : World → Prop} (G : PGood P) {e : Env} {qty px : Nat} {aw : Bool} {w w' : World}
    {cl cs : Bool} (hj : e.j < 8) (hw : P w) (h : pureTradeNettedCore e qty px aw w = some (w', cl, cs)) :
    P w' ∧ (cl = true → imOk e.cur w'.pa = true) ∧ (cs = true → imOk e.cur w'.pb = true) := by
  unfold pureTradeNettedCore at h; split at h; cases h; dsimp only at h; split at h; cases h
  rename_i w1 hw1
  have hI1 : P w1 := ite_pres hw (fun w1 h1 => (PresP.viaSwap G.swap (G.core e 1 _ px aw)) hj w w1 hw h1) hw1
  split at h; cases h
  rename_i w2 hw2; obtain ⟨hI2, hf2, hf3⟩ := step2_gen G hj hI1 hw2
  have key := fun q w3 (h3 : pureTradeCore e 0 q px aw w2 = some w3) =>
    And.intro (G.core e 0 q px aw hj w2 w3 hI2 h3) (pureTradeCore_mode0_im h3)
  grind [Option.map_eq_some_iff]

theorem pureTradeCore_j {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (h : pureTradeCore e mode qty px aw w = some w') : e.j < 8 :=
  Classical.byContradiction fun hc => Option.some_ne_none _ ((ifP (Or.inr hc)).symm.trans h).symm

theorem pureTradeNettedCore_j {e : Env} {qty px : Nat} {aw : Bool} {w : World} {r : World × Bool × Bool}
    (h : pureTradeNettedCore e qty px aw w = some r) : e.j < 8 :=
  Classical.byContradiction fun hc => Option.some_ne_none _ ((ifP (Or.inr hc)).symm.trans h).symm

def AllInv (w : World) : Prop :=
  bucketConserved w.dex ∧ (∀ i, i < 8 → mktPnlSolvent (w.mkts i) ∧ oiBalanced (w.mkts i)) ∧
  pflMmExact w.pa ∧ pflMmExact w.pb
theorem Inv.all {w : World} (hw : Inv w) : AllInv w :=
  ⟨hw.bucket, fun i hi => ⟨(hw.mkt i hi).solvent, (hw.mkt i hi).2.2⟩, hw.mmA, hw.mmB⟩

/-! ### Public theorems -/

theorem pureTradeCore_preserves_Core {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Core w) (h : pureTradeCore e mode qty px aw w = some w') : Core w' :=
  pureTradeCore_core e mode qty px aw (pureTradeCore_j h) w w' hw h
theorem pureTradeCore_preserves_Inv {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Inv w) (h : pureTradeCore e mode qty px aw w = some w') : Inv w' :=
  pureTradeCore_pres e mode qty px aw (pureTradeCore_j h) w w' hw h
theorem pureTradeCore_preserves_bucketConserved {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Core w) (h : pureTradeCore e mode qty px aw w = some w') : bucketConserved w'.dex :=
  (pureTradeCore_preserves_Core hw h).bucket
theorem pureTradeCore_preserves_oiBalanced {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Core w) (h : pureTradeCore e mode qty px aw w = some w') : ∀ i, i < 8 → oiBalanced (w'.mkts i) :=
  (pureTradeCore_preserves_Core hw h).oi
theorem pureTradeCore_preserves_pflMmExact {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Core w) (h : pureTradeCore e mode qty px aw w = some w') : pflMmExact w'.pa ∧ pflMmExact w'.pb :=
  ⟨(pureTradeCore_preserves_Core hw h).mmA, (pureTradeCore_preserves_Core hw h).mmB⟩
theorem pureTradeCore_preserves_mktPnlSolvent {e : Env} {mode qty px : Nat} {aw : Bool} {w w' : World}
    (hw : Inv w) (h : pureTradeCore e mode qty px aw w = some w') : ∀ i, i < 8 → mktPnlSolvent (w'.mkts i) :=
  fun i hi => ((pureTradeCore_preserves_Inv hw h).mkt i hi).solvent
theorem pureTradeNettedCore_preserves_Core {e : Env} {qty px : Nat} {aw : Bool} {w w' : World}
    {cl cs : Bool} (hw : Core w) (h : pureTradeNettedCore e qty px aw w = some (w', cl, cs)) : Core w' :=
  (netted_gen PGood.core' (pureTradeNettedCore_j h) hw h).1
theorem pureTradeNettedCore_preserves_all_invariants {e : Env} {qty px : Nat} {aw : Bool} {w w' : World}
    {cl cs : Bool} (hw : Inv w) (h : pureTradeNettedCore e qty px aw w = some (w', cl, cs)) : Inv w' ∧ AllInv w' :=
  let hI := (netted_gen PGood.inv (pureTradeNettedCore_j h) hw h).1; ⟨hI, hI.all⟩

private theorem pureOp11Trade_gen {P : World → Prop} (G : PGood P) {e : Env} {mode qty px : Nat} {w w' : World}
    (hw : P w) (h : pureOp11Trade e mode qty px w = some w') : P w' := by
  have h := (Option.ite_none_right_eq_some.mp h).2
  split at h
  · obtain ⟨⟨w1, cl, cs⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (netted_gen G (pureTradeNettedCore_j h1) hw h1).1
  · exact G.core e mode qty px true (pureTradeCore_j h) w w' hw h

theorem pureOp11Trade_preserves_Core {e : Env} {mode qty px : Nat} {w w' : World}
    (hw : Core w) (h : pureOp11Trade e mode qty px w = some w') : Core w' := pureOp11Trade_gen PGood.core' hw h
theorem pureOp11Trade_preserves_all_invariants {e : Env} {mode qty px : Nat} {w w' : World}
    (hw : Inv w) (h : pureOp11Trade e mode qty px w = some w') : Inv w' ∧ AllInv w' :=
  let hI := pureOp11Trade_gen PGood.inv hw h; ⟨hI, hI.all⟩

theorem step_gen {P : World → Prop} (G : PGood P) {cur : Nat} {w w' : World} {o : MatchLeg} {ft fl : Bool}
    (hw : P w) (h : pureOp23MatcherStep cur w o = some (w', ft, fl)) :
    P w' ∧ (ft = true → imOk cur w'.pa = true) ∧ (fl = true → imOk cur w'.pb = true) ∧
    (o.mode = 0 → ft = true ∧ fl = true) := by
  unfold pureOp23MatcherStep at h; dsimp only at h; split at h
  · obtain ⟨t, ht, hr⟩ := Option.map_eq_some_iff.mp h
    have hP : P (if o.takerIsLong = true then w else swapW w) := by split <;> first | exact hw | exact G.swap _ hw
    generalize (if o.takerIsLong = true then w else swapW w) = w0 at ht hP
    have key : P t.1 ∧ (t.2.1 = true → imOk cur t.1.pa = true) ∧ (t.2.2 = true → imOk cur t.1.pb = true) ∧
        (o.mode = 0 → t.2.1 = true ∧ t.2.2 = true) := by
      split at ht
      · have N := netted_gen (w' := t.1) (cl := t.2.1) (cs := t.2.2) G (pureTradeNettedCore_j ht) hP ht
        exact ⟨N.1, N.2.1, N.2.2, fun h0 => by omega⟩
      · obtain ⟨w1, h1, rfl⟩ := Option.map_eq_some_iff.mp ht
        exact ⟨G.core _ _ _ _ _ (pureTradeCore_j h1) _ w1 hP h1,
          fun hc => (pureTradeCore_mode0_im (of_decide_eq_true hc ▸ h1)).1,
          fun hc => (pureTradeCore_mode0_im (of_decide_eq_true hc ▸ h1)).2, fun h0 => by simp [h0]⟩
    split at hr <;> cases hr
    all_goals first | exact key | exact ⟨G.swap _ key.1, key.2.2.1, key.2.1, fun h0 => (key.2.2.2 h0).symm⟩
  · cases h

theorem runLegs_gen {P : World → Prop} (G : PGood P) (cur : Nat) :
    ∀ (legs : List MatchLeg) (w w' : World), P w → runLegs cur w legs = some w' → P w'
  | [], _, _, hw, h => by simp only [runLegs] at h; cases h; exact hw
  | _ :: os, w, w', hw, h => by
    simp only [runLegs] at h; split at h; cases h; exact runLegs_gen G cur os _ w' (step_gen G hw ‹_›).1 h

theorem runLegs_append (cur : Nat) : ∀ (a b : List MatchLeg) (w : World),
    runLegs cur w (a ++ b) = (runLegs cur w a).bind (fun w1 => runLegs cur w1 b)
  | [], _, _ => by simp [runLegs]
  | _ :: os, b, w => by simp only [List.cons_append, runLegs]; split; rfl; exact runLegs_append cur os b _

private theorem pureOp23MatcherBatch_gen {P : World → Prop} (G : PGood P) {cur : Nat} {w w' : World}
    {legs : List MatchLeg} (hw : P w) (h : pureOp23MatcherBatch cur w legs = some w') : P w' := by
  unfold pureOp23MatcherBatch at h; split at h; exact runLegs_gen G cur legs w w' hw h; cases h

theorem pureOp23MatcherBatch_preserves_Core {cur : Nat} {w w' : World} {legs : List MatchLeg}
    (hw : Core w) (h : pureOp23MatcherBatch cur w legs = some w') : Core w' :=
  pureOp23MatcherBatch_gen PGood.core' hw h
theorem pureOp23MatcherBatch_preserves_all_invariants {cur : Nat} {w w' : World} {legs : List MatchLeg}
    (hw : Inv w) (h : pureOp23MatcherBatch cur w legs = some w') : Inv w' ∧ AllInv w' :=
  let hI := pureOp23MatcherBatch_gen PGood.inv hw h; ⟨hI, hI.all⟩

theorem pureOp23MatcherBatch_intermediate_opening_leg_im_enforced {cur : Nat} {w w' : World}
    {legs pre post : List MatchLeg} {o : MatchLeg}
    (hsplit : legs = pre ++ o :: post) (h : pureOp23MatcherBatch cur w legs = some w') :
    ∃ wMid wNext ft fl, runLegs cur w pre = some wMid ∧ pureOp23MatcherStep cur wMid o = some (wNext, ft, fl) ∧
      (ft = true → imOk cur wNext.pa = true) ∧ (fl = true → imOk cur wNext.pb = true) ∧
      (o.mode = 0 → ft = true ∧ fl = true ∧ imOk cur wNext.pa = true ∧ imOk cur wNext.pb = true) := by
  unfold pureOp23MatcherBatch at h; split at h
  · subst hsplit; rw [runLegs_append] at h; simp only [Option.bind_eq_some_iff] at h
    obtain ⟨wMid, hMid, h2⟩ := h; simp only [runLegs] at h2; split at h2; cases h2
    rename_i wNext ft fl hs; obtain ⟨_, b, c, d⟩ := step_gen PGood.triv trivial hs
    exact ⟨wMid, wNext, ft, fl, hMid, hs, b, c, fun h0 => ⟨(d h0).1, (d h0).2, b (d h0).1, c (d h0).2⟩⟩
  · cases h

def zeroLeg : PureLeg := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def exWorld : World where
  dex := ⟨2000000, 2000000, 0, 0, 0, 0⟩
  mkts := fun _ => ⟨0, 10, 100, 1000000, 1000, 500, 0, 10, 1000000000000, 0, 0, 0, 0, 0, ADL1, ADL1, 0, 0,
    0, 0, 0, 0, 0⟩
  pa := ⟨⟨1000000, 0, 0, 0⟩, fun _ => zeroLeg⟩
  pb := ⟨⟨1000000, 0, 0, 0⟩, fun _ => zeroLeg⟩
theorem exWorld_inv : Inv exWorld :=
  ⟨by simp [bucketConserved, exWorld], fun _ _ => by simp [MktInv, frontCap, oiBalanced, exWorld],
   fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   by simp [pflMmExact, exWorld, sumR, zeroLeg], by simp [pflMmExact, exWorld, sumR, zeroLeg]⟩
theorem exWorld_open_succeeds : (pureTradeCore ⟨0, 10⟩ 0 1000000 1000000 false exWorld).isSome = true := by
  decide +kernel
theorem exWorld_op23_open_succeeds :
    (pureOp23MatcherBatch 10 exWorld [⟨0, true, 1000000, 0, 0, 1000000, 1000000⟩]).isSome = true := by
  decide +kernel

end Percolator.Verify.PureTradeCore
