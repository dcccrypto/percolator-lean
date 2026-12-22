import Percolator.Oracles.Proofs.OracleAdapterCommon

/-!
# Percolator.Oracles.Proofs.OracleAdapterInit

Kernel-pure proofs of `AdapterInitAuthAndPin` and `AdapterInitRejectsBadAuthOrParams`
directly over REAL compiled `Percolator.OracleAdapter.dispatch` under `AgaveTxBounds`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit

/-! ### Compositional Memory-Span Frame (`WritesInSpan`) -/

private def WritesInSpan (base : Ptr) (len : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a u, s.stackSp.toNat < ACC_MEM_LO.toNat → m s = .ok a u →
    u.stackSp = s.stackSp ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat base len x → u.mem x = s.mem x

private theorem WritesInSpan.pure {base : Ptr} {len : Nat} {α : Type} (a : α) :
    WritesInSpan base len (Pure.pure a : SolanaM α) := by
  intro s _ u _ h
  cases h
  exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem WritesInSpan.require {base : Ptr} {len : Nat} (c : Bool) (e : UInt64) :
    WritesInSpan base len (SolanaM.require c e) := by
  intro s _ u _ h
  cases c
  · cases h
  · cases h
    exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem WritesInSpan.bind {base : Ptr} {len : Nat} {α β : Type}
    {m : SolanaM α} {k : α → SolanaM β}
    (hm : WritesInSpan base len m) (hk : ∀ a, WritesInSpan base len (k a)) :
    WritesInSpan base len (m >>= k) := by
  intro s b u hSp h
  obtain ⟨a, s1, h1, h2⟩ := step_bind h
  obtain ⟨hSp1, hM1⟩ := hm s a s1 hSp h1
  obtain ⟨hSp2, hM2⟩ := hk a s1 b u (hSp1 ▸ hSp) h2
  exact ⟨hSp2.trans hSp1, fun x hAcc hx => (hM2 x hAcc hx).trans (hM1 x hAcc hx)⟩

private theorem WritesInSpan.ite {base : Ptr} {len : Nat} {α : Type}
    {p : Prop} [Decidable p] {t f : SolanaM α}
    (ht : WritesInSpan base len t) (hf : WritesInSpan base len f) :
    WritesInSpan base len (if p then t else f) := by
  split
  · exact ht
  · exact hf

private theorem WritesInSpan.of_state_eq {base : Ptr} {len : Nat} {α : Type} {m : SolanaM α}
    (hEq : ∀ s a u, m s = .ok a u → u = s) : WritesInSpan base len m := by
  intro s a u _ h
  rw [hEq s a u h]
  exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem WritesInSpan.loadU8 {base : Ptr} {len : Nat} (p o : Ptr) :
    WritesInSpan base len (loadU8 p o) :=
  WritesInSpan.of_state_eq fun _ _ _ h => by
    cases h
    rfl

private theorem WritesInSpan.rawLoadU8 {base : Ptr} {len : Nat} (p : Ptr) :
    WritesInSpan base len (rawLoadU8 p) :=
  WritesInSpan.of_state_eq fun _ _ _ h => by
    cases h
    rfl

private theorem WritesInSpan.loadU64 {base : Ptr} {len : Nat} (p o : Ptr) :
    WritesInSpan base len (loadU64 p o) :=
  WritesInSpan.of_state_eq fun _ _ _ h => by
    cases h
    rfl

private theorem WritesInSpan.nextCursor {base : Ptr} {len : Nat} (v : AccountView) :
    WritesInSpan base len (AccountView.nextCursor v) :=
  WritesInSpan.of_state_eq fun s _ u h => ((nextCursor_ok_iff v _ s u).mp h).1

private theorem wspan_to_inSpanNat {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off w : Nat} {x : UInt64}
    (hFit : off + w ≤ len)
    (hW : WSpan (base + UInt64.ofNat off) w x) :
    inSpanNat base len x := by
  unfold WSpan at hW
  unfold inSpanNat
  have hOff : (base + UInt64.ofNat off).toNat = base.toNat + off := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
  rw [hOff] at hW
  omega

private theorem WritesInSpan.storeU8 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt8)
    (hFit : off.toNat + 1 ≤ len) :
    WritesInSpan base len (storeU8 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem WritesInSpan.storeU32 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt32)
    (hFit : off.toNat + 4 ≤ len) :
    WritesInSpan base len (storeU32 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem WritesInSpan.storeU64 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt64)
    (hFit : off.toNat + 8 ≤ len) :
    WritesInSpan base len (storeU64 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem WritesInSpan.pubkeyCopy {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (src : Ptr)
    (hFit : off.toNat + 32 ≤ len) :
    WritesInSpan base len (LeanSVM.pubkeyCopy (base + off) src) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem WritesInSpan.zeroWords {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {words : UInt64}
    (hFit : words.toNat * 8 ≤ len) :
    WritesInSpan base len (CPI.zeroWords base 0 words) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (wspan_to_inSpanNat hNW (off := 0) (w := words.toNat * 8) (by omega)
      (by simpa [UInt64.add_zero] using hW))

private def ReachFin (base : Ptr) (len : Nat) (fin : UInt8 → SolanaM Unit) (m : SolanaM Unit) : Prop :=
  ∀ s s', s.stackSp.toNat < ACC_MEM_LO.toNat → m s = .ok () s' →
    ∃ fl u, u.stackSp.toNat < ACC_MEM_LO.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat base len x → u.mem x = s.mem x) ∧
      fin fl u = .ok () s'

private theorem ReachFin.fin {base : Ptr} {len : Nat} {fin : UInt8 → SolanaM Unit} (fl : UInt8) :
    ReachFin base len fin (fin fl) :=
  fun s _ hSp h => ⟨fl, s, hSp, fun _ _ _ => rfl, h⟩

private theorem ReachFin.bind {base : Ptr} {len : Nat} {fin : UInt8 → SolanaM Unit} {α : Type}
    {m : SolanaM α} {k : α → SolanaM Unit}
    (hm : WritesInSpan base len m) (hk : ∀ a, ReachFin base len fin (k a)) :
    ReachFin base len fin (m >>= k) := by
  intro s s' hSp h
  obtain ⟨a, u, h1, h2⟩ := step_bind h
  obtain ⟨hSpU, hFr1⟩ := hm s a u hSp h1
  obtain ⟨fl, v, hSpV, hFr2, hFin⟩ := hk a u s' (hSpU ▸ hSp) h2
  exact ⟨fl, v, hSpV, fun x hAcc hx => (hFr2 x hAcc hx).trans (hFr1 x hAcc hx), hFin⟩

private theorem ReachFin.ite {base : Ptr} {len : Nat} {fin : UInt8 → SolanaM Unit}
    {p : Prop} [Decidable p] {t f : SolanaM Unit}
    (ht : ReachFin base len fin t) (hf : ReachFin base len fin f) :
    ReachFin base len fin (if p then t else f) := by
  split
  · exact ht
  · exact hf

/-! ### Op 0 (`handleInitAdapter`) Core Extraction, Frame & Promises 1–2 -/

private theorem initAdapter_writes_and_post
    {aData : Ptr} {adpLen : UInt64} {pdaBump feedType qFeedType : UInt8}
    {percProg mkt feed : AccountView} {ix : LeanSVM.ByteSlice} {n : UInt64}
    {maxFeedAge maxConfBps fundBpsStep : UInt64} {s s' : SvmState}
    (hSp : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hValidA : SpanValid aData adpLen)
    (hSz : adpLen = AdpOff.size ∨ adpLen = AdpOff.hybridSize)
    (hDP : spansDisjoint aData adpLen (keyPtr percProg) 32)
    (hDM : spansDisjoint aData adpLen (keyPtr mkt) 32)
    (hDF : spansDisjoint aData adpLen (keyPtr feed) 32)
    (hDO : spansDisjoint aData adpLen (ownerPtr feed) 32)
    (hKPAcc : ACC_MEM_LO.toNat ≤ (keyPtr percProg).toNat)
    (hKMAcc : ACC_MEM_LO.toNat ≤ (keyPtr mkt).toNat)
    (hKFAcc : ACC_MEM_LO.toNat ≤ (keyPtr feed).toNat)
    (hKOAcc : ACC_MEM_LO.toNat ≤ (ownerPtr feed).toNat)
    (hNP : (keyPtr percProg).toNat + 32 ≤ 2 ^ 64)
    (hNM : (keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (hNF : (keyPtr feed).toNat + 32 ≤ 2 ^ 64)
    (hNO : (ownerPtr feed).toNat + 32 ≤ 2 ^ 64)
    (h : (do
      CPI.zeroWords aData 0 (adpLen >>> 3)
      let mut flags : UInt8 := 0
      if ix.len >= 60 then
        pubkeyCopy (aData + AdpOff.feedId) (ix.ptr + 28)
        flags := flags ||| FLAG_PIN_FID
      if n >= 6 then
        SolanaM.require (qFeedType <= FEED_SWITCHBOARD) OErr.badFeedFormat
        let qFeed ← AccountView.nextCursor feed
        SolanaM.require ((← rawLoadU8 qFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
        pubkeyCopy (aData + AdpOff.quoteFeed)      (AccountView.keyPtr qFeed)
        pubkeyCopy (aData + AdpOff.quoteFeedOwner) (AccountView.ownerPtr qFeed)
        flags := flags ||| FLAG_HAS_QUOTE
        if ix.len >= 92 then
          let qf0 ← loadU64 ix.ptr 60
          let qf1 ← loadU64 ix.ptr 68
          let qf2 ← loadU64 ix.ptr 76
          let qf3 ← loadU64 ix.ptr 84
          if (qf0 ||| qf1 ||| qf2 ||| qf3) != 0 then
            pubkeyCopy (aData + AdpOff.quoteFeedId) (ix.ptr + 60)
            flags := flags ||| FLAG_PIN_QFID
      if ix.len >= 117 then
        let hybridAh  ← loadU8  ix.ptr 92
        let alphaBps  ← loadU64 ix.ptr 93
        let maxDevBps ← loadU64 ix.ptr 101
        let initEwma  ← loadU64 ix.ptr 109
        SolanaM.require (alphaBps <= BPS_DEN && maxDevBps <= BPS_DEN && initEwma <= MAX_PRICE) PErr.invalidParams
        SolanaM.require (alphaBps > 0 || hybridAh != 0) PErr.invalidParams
        if hybridAh != 0 then
          SolanaM.require (adpLen == AdpOff.hybridSize) Err.invalidAccountData
          flags := flags ||| FLAG_HYBRID_AH
        storeU64 aData AdpOff.ewmaAlphaBps  alphaBps
        storeU64 aData AdpOff.ewmaMaxDevBps maxDevBps
        storeU64 aData AdpOff.ewmaPrice     initEwma
      storeU32 aData AdpOff.magic MAGIC_ADAPTER
      storeU8  aData AdpOff.pdaBump pdaBump
      storeU8  aData AdpOff.feedType feedType
      storeU8  aData AdpOff.quoteFeedType qFeedType
      storeU8  aData AdpOff.flags flags
      pubkeyCopy (aData + AdpOff.percProg)    (AccountView.keyPtr percProg)
      pubkeyCopy (aData + AdpOff.market)      (AccountView.keyPtr mkt)
      pubkeyCopy (aData + AdpOff.feedAccount) (AccountView.keyPtr feed)
      pubkeyCopy (aData + AdpOff.feedOwner)   (AccountView.ownerPtr feed)
      storeU64 aData AdpOff.maxFeedAge        maxFeedAge
      storeU64 aData AdpOff.maxConfBps        maxConfBps
      storeU64 aData AdpOff.fundingBpsPerStep fundBpsStep) s = .ok () s') :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat aData adpLen.toNat x → s'.mem x = s.mem x) ∧
    s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧
    s'.readU8 (aData + AdpOff.feedType) = feedType ∧
    readPubkey s' (aData + AdpOff.percProg) = readPubkey s (keyPtr percProg) ∧
    readPubkey s' (aData + AdpOff.market) = readPubkey s (keyPtr mkt) ∧
    readPubkey s' (aData + AdpOff.feedAccount) = readPubkey s (keyPtr feed) ∧
    readPubkey s' (aData + AdpOff.feedOwner) = readPubkey s (ownerPtr feed) ∧
    s'.readU64 (aData + AdpOff.maxFeedAge) = maxFeedAge ∧
    s'.readU64 (aData + AdpOff.maxConfBps) = maxConfBps ∧
    s'.readU64 (aData + AdpOff.fundingBpsPerStep) = fundBpsStep := by
  have hNW : aData.toNat + adpLen.toNat ≤ 2 ^ 64 := Nat.le_of_lt hValidA.2
  have hLenGe : 312 ≤ adpLen.toNat := by
    rcases hSz with rfl | rfl
    · decide
    · decide
  have hWords : (adpLen >>> 3).toNat * 8 ≤ adpLen.toNat := by
    rcases hSz with rfl | rfl
    · decide
    · decide
  let fin (fl : UInt8) : SolanaM Unit := do
    storeU32 aData AdpOff.magic MAGIC_ADAPTER
    storeU8  aData AdpOff.pdaBump pdaBump
    storeU8  aData AdpOff.feedType feedType
    storeU8  aData AdpOff.quoteFeedType qFeedType
    storeU8  aData AdpOff.flags fl
    pubkeyCopy (aData + AdpOff.percProg)    (AccountView.keyPtr percProg)
    pubkeyCopy (aData + AdpOff.market)      (AccountView.keyPtr mkt)
    pubkeyCopy (aData + AdpOff.feedAccount) (AccountView.keyPtr feed)
    pubkeyCopy (aData + AdpOff.feedOwner)   (AccountView.ownerPtr feed)
    storeU64 aData AdpOff.maxFeedAge        maxFeedAge
    storeU64 aData AdpOff.maxConfBps        maxConfBps
    storeU64 aData AdpOff.fundingBpsPerStep fundBpsStep
  have hReach : ReachFin aData adpLen.toNat fin (do
      CPI.zeroWords aData 0 (adpLen >>> 3)
      let mut flags : UInt8 := 0
      if ix.len >= 60 then
        pubkeyCopy (aData + AdpOff.feedId) (ix.ptr + 28)
        flags := flags ||| FLAG_PIN_FID
      if n >= 6 then
        SolanaM.require (qFeedType <= FEED_SWITCHBOARD) OErr.badFeedFormat
        let qFeed ← AccountView.nextCursor feed
        SolanaM.require ((← rawLoadU8 qFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
        pubkeyCopy (aData + AdpOff.quoteFeed)      (AccountView.keyPtr qFeed)
        pubkeyCopy (aData + AdpOff.quoteFeedOwner) (AccountView.ownerPtr qFeed)
        flags := flags ||| FLAG_HAS_QUOTE
        if ix.len >= 92 then
          let qf0 ← loadU64 ix.ptr 60
          let qf1 ← loadU64 ix.ptr 68
          let qf2 ← loadU64 ix.ptr 76
          let qf3 ← loadU64 ix.ptr 84
          if (qf0 ||| qf1 ||| qf2 ||| qf3) != 0 then
            pubkeyCopy (aData + AdpOff.quoteFeedId) (ix.ptr + 60)
            flags := flags ||| FLAG_PIN_QFID
      if ix.len >= 117 then
        let hybridAh  ← loadU8  ix.ptr 92
        let alphaBps  ← loadU64 ix.ptr 93
        let maxDevBps ← loadU64 ix.ptr 101
        let initEwma  ← loadU64 ix.ptr 109
        SolanaM.require (alphaBps <= BPS_DEN && maxDevBps <= BPS_DEN && initEwma <= MAX_PRICE) PErr.invalidParams
        SolanaM.require (alphaBps > 0 || hybridAh != 0) PErr.invalidParams
        if hybridAh != 0 then
          SolanaM.require (adpLen == AdpOff.hybridSize) Err.invalidAccountData
          flags := flags ||| FLAG_HYBRID_AH
        storeU64 aData AdpOff.ewmaAlphaBps  alphaBps
        storeU64 aData AdpOff.ewmaMaxDevBps maxDevBps
        storeU64 aData AdpOff.ewmaPrice     initEwma
      storeU32 aData AdpOff.magic MAGIC_ADAPTER
      storeU8  aData AdpOff.pdaBump pdaBump
      storeU8  aData AdpOff.feedType feedType
      storeU8  aData AdpOff.quoteFeedType qFeedType
      storeU8  aData AdpOff.flags flags
      pubkeyCopy (aData + AdpOff.percProg)    (AccountView.keyPtr percProg)
      pubkeyCopy (aData + AdpOff.market)      (AccountView.keyPtr mkt)
      pubkeyCopy (aData + AdpOff.feedAccount) (AccountView.keyPtr feed)
      pubkeyCopy (aData + AdpOff.feedOwner)   (AccountView.ownerPtr feed)
      storeU64 aData AdpOff.maxFeedAge        maxFeedAge
      storeU64 aData AdpOff.maxConfBps        maxConfBps
      storeU64 aData AdpOff.fundingBpsPerStep fundBpsStep) := by
    refine ReachFin.bind (WritesInSpan.zeroWords hNW hWords) fun _ => ?_
    dsimp only
    have hJp3 : ∀ fl : UInt8, ReachFin aData adpLen.toNat fin (fin fl) := ReachFin.fin
    have hJp2 : ∀ fl : UInt8, ReachFin aData adpLen.toNat fin (if ix.len ≥ 117 then
        loadU8 ix.ptr 92 >>= fun hybridAh =>
        loadU64 ix.ptr 93 >>= fun alphaBps =>
        loadU64 ix.ptr 101 >>= fun maxDevBps =>
        loadU64 ix.ptr 109 >>= fun initEwma =>
        SolanaM.require
            (alphaBps ≤ BPS_DEN && maxDevBps ≤ BPS_DEN && initEwma ≤ MAX_PRICE) PErr.invalidParams >>= fun _ =>
        SolanaM.require (alphaBps > 0 || hybridAh != 0) PErr.invalidParams >>= fun _ =>
        (if (hybridAh != 0) = true then
          SolanaM.require (adpLen == AdpOff.hybridSize) Err.invalidAccountData >>= fun _ =>
          storeU64 aData AdpOff.ewmaAlphaBps alphaBps >>= fun _ =>
          storeU64 aData AdpOff.ewmaMaxDevBps maxDevBps >>= fun _ =>
          storeU64 aData AdpOff.ewmaPrice initEwma >>= fun _ =>
          fin (fl ||| FLAG_HYBRID_AH)
        else
          storeU64 aData AdpOff.ewmaAlphaBps alphaBps >>= fun _ =>
          storeU64 aData AdpOff.ewmaMaxDevBps maxDevBps >>= fun _ =>
          storeU64 aData AdpOff.ewmaPrice initEwma >>= fun _ =>
          fin fl)
      else fin fl) := fun fl =>
      ReachFin.ite
        (ReachFin.bind (WritesInSpan.loadU8 _ _) fun hybridAh =>
         ReachFin.bind (WritesInSpan.loadU64 _ _) fun alphaBps =>
         ReachFin.bind (WritesInSpan.loadU64 _ _) fun maxDevBps =>
         ReachFin.bind (WritesInSpan.loadU64 _ _) fun initEwma =>
         ReachFin.bind (WritesInSpan.require _ _) fun _ =>
         ReachFin.bind (WritesInSpan.require _ _) fun _ =>
         ReachFin.ite
           (ReachFin.bind (WritesInSpan.require _ _) fun _ =>
            ReachFin.bind (WritesInSpan.storeU64 hNW _ (by
                change 288 + 8 ≤ _
                omega)) fun _ =>
            ReachFin.bind (WritesInSpan.storeU64 hNW _ (by
                change 304 + 8 ≤ _
                omega)) fun _ =>
            ReachFin.bind (WritesInSpan.storeU64 hNW _ (by
                change 296 + 8 ≤ _
                omega)) fun _ =>
            hJp3 _)
           (ReachFin.bind (WritesInSpan.storeU64 hNW _ (by
               change 288 + 8 ≤ _
               omega)) fun _ =>
            ReachFin.bind (WritesInSpan.storeU64 hNW _ (by
                change 304 + 8 ≤ _
                omega)) fun _ =>
            ReachFin.bind (WritesInSpan.storeU64 hNW _ (by
                change 296 + 8 ≤ _
                omega)) fun _ =>
            hJp3 _))
        (hJp3 fl)
    have hJp1 : ∀ fl : UInt8, ReachFin aData adpLen.toNat fin (if n ≥ 6 then
        SolanaM.require (qFeedType ≤ FEED_SWITCHBOARD) OErr.badFeedFormat >>= fun _ =>
        AccountView.nextCursor feed >>= fun qFeed =>
        rawLoadU8 qFeed >>= fun d =>
        SolanaM.require (d == ABI.nonDupMarker) PErr.aliasedAccounts >>= fun _ =>
        pubkeyCopy (aData + AdpOff.quoteFeed) (AccountView.keyPtr qFeed) >>= fun _ =>
        pubkeyCopy (aData + AdpOff.quoteFeedOwner) (AccountView.ownerPtr qFeed) >>= fun _ =>
        (if ix.len ≥ 92 then
          loadU64 ix.ptr 60 >>= fun qf0 =>
          loadU64 ix.ptr 68 >>= fun qf1 =>
          loadU64 ix.ptr 76 >>= fun qf2 =>
          loadU64 ix.ptr 84 >>= fun qf3 =>
          (if ((qf0 ||| qf1 ||| qf2 ||| qf3) != 0) = true then
            pubkeyCopy (aData + AdpOff.quoteFeedId) (ix.ptr + 60) >>= fun _ =>
            (if ix.len ≥ 117 then _ else fin ((fl ||| FLAG_HAS_QUOTE) ||| FLAG_PIN_QFID))
          else (if ix.len ≥ 117 then _ else fin (fl ||| FLAG_HAS_QUOTE)))
        else (if ix.len ≥ 117 then _ else fin (fl ||| FLAG_HAS_QUOTE)))
      else (if ix.len ≥ 117 then _ else fin fl)) := fun fl =>
      ReachFin.ite
        (ReachFin.bind (WritesInSpan.require _ _) fun _ =>
         ReachFin.bind (WritesInSpan.nextCursor _) fun qFeed =>
         ReachFin.bind (WritesInSpan.rawLoadU8 _) fun _ =>
         ReachFin.bind (WritesInSpan.require _ _) fun _ =>
         ReachFin.bind (WritesInSpan.pubkeyCopy hNW _ (by
             change 192 + 32 ≤ _
             omega)) fun _ =>
         ReachFin.bind (WritesInSpan.pubkeyCopy hNW _ (by
             change 224 + 32 ≤ _
             omega)) fun _ =>
         ReachFin.ite
           (ReachFin.bind (WritesInSpan.loadU64 _ _) fun _ =>
            ReachFin.bind (WritesInSpan.loadU64 _ _) fun _ =>
            ReachFin.bind (WritesInSpan.loadU64 _ _) fun _ =>
            ReachFin.bind (WritesInSpan.loadU64 _ _) fun _ =>
            ReachFin.ite
              (ReachFin.bind (WritesInSpan.pubkeyCopy hNW _ (by
                  change 256 + 32 ≤ _
                  omega)) fun _ => hJp2 _)
              (hJp2 _))
           (hJp2 _))
        (hJp2 fl)
    exact ReachFin.ite
      (ReachFin.bind (WritesInSpan.pubkeyCopy hNW _ (by
          change 160 + 32 ≤ _
          omega)) fun _ => hJp1 _)
      (hJp1 0)
  have hFinW : ∀ fl, WritesInSpan aData adpLen.toNat (fin fl) := by
    intro fl
    dsimp only [fin]
    refine WritesInSpan.bind (WritesInSpan.storeU32 hNW _ (by
        change 0 + 4 ≤ _
        omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.storeU8 hNW _ (by
          change 4 + 1 ≤ _
          omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.storeU8 hNW _ (by
          change 5 + 1 ≤ _
          omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.storeU8 hNW _ (by
          change 6 + 1 ≤ _
          omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.storeU8 hNW _ (by
          change 7 + 1 ≤ _
          omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.pubkeyCopy hNW _ (by
          change 8 + 32 ≤ _
          omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.pubkeyCopy hNW _ (by
          change 40 + 32 ≤ _
          omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.pubkeyCopy hNW _ (by
          change 72 + 32 ≤ _
          omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.pubkeyCopy hNW _ (by
          change 128 + 32 ≤ _
          omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.storeU64 hNW _ (by
          change 104 + 8 ≤ _
          omega)) fun _ =>
      WritesInSpan.bind (WritesInSpan.storeU64 hNW _ (by
          change 112 + 8 ≤ _
          omega)) fun _ =>
      WritesInSpan.storeU64 hNW _ (by
          change 120 + 8 ≤ _
          omega)
  obtain ⟨fl, u, hSpU, hFramePre, hFin⟩ := hReach s s' hSp h
  obtain ⟨_, hFrameFin⟩ := hFinW fl u () s' hSpU hFin
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h312 : AdpOff.size.toNat = 312 := rfl
  have hOut : readPubkey u (keyPtr percProg) = readPubkey s (keyPtr percProg) ∧
      readPubkey u (keyPtr mkt) = readPubkey s (keyPtr mkt) ∧
      readPubkey u (keyPtr feed) = readPubkey s (keyPtr feed) ∧
      readPubkey u (ownerPtr feed) = readPubkey s (ownerPtr feed) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact readPubkey_eq_of_inSpanNat hNP fun x hx =>
        hFramePre x (by unfold inSpanNat at hx
                        omega) fun hi => by
          unfold spansDisjoint at hDP
          unfold inSpanNat at hi hx
          omega
    · exact readPubkey_eq_of_inSpanNat hNM fun x hx =>
        hFramePre x (by unfold inSpanNat at hx
                        omega) fun hi => by
          unfold spansDisjoint at hDM
          unfold inSpanNat at hi hx
          omega
    · exact readPubkey_eq_of_inSpanNat hNF fun x hx =>
        hFramePre x (by unfold inSpanNat at hx
                        omega) fun hi => by
          unfold spansDisjoint at hDF
          unfold inSpanNat at hi hx
          omega
    · exact readPubkey_eq_of_inSpanNat hNO fun x hx =>
        hFramePre x (by unfold inSpanNat at hx
                        omega) fun hi => by
          unfold spansDisjoint at hDO
          unfold inSpanNat at hi hx
          omega
  dsimp only [fin] at hFin
  svm_symexec hFin
  have hv312 : SpanValid aData AdpOff.size := SpanValid.mono (by omega) hValidA
  have hDP312 : spansDisjoint aData AdpOff.size (keyPtr percProg) 32 := by
    unfold spansDisjoint at hDP ⊢
    omega
  have hDM312 : spansDisjoint aData AdpOff.size (keyPtr mkt) 32 := by
    unfold spansDisjoint at hDM ⊢
    omega
  have hDF312 : spansDisjoint aData AdpOff.size (keyPtr feed) 32 := by
    unfold spansDisjoint at hDF ⊢
    omega
  have hDO312 : spansDisjoint aData AdpOff.size (ownerPtr feed) 32 := by
    unfold spansDisjoint at hDO ⊢
    omega
  refine ⟨fun x hAcc hx => (hFrameFin x hAcc hx).trans (hFramePre x hAcc hx),
    by svm_frame_close, by svm_frame_close,
    (by svm_frame_close : readPubkey s' (aData + AdpOff.percProg) = readPubkey u (keyPtr percProg)).trans hOut.1,
    (by svm_frame_close : readPubkey s' (aData + AdpOff.market) = readPubkey u (keyPtr mkt)).trans hOut.2.1,
    (by svm_frame_close : readPubkey s' (aData + AdpOff.feedAccount) = readPubkey u (keyPtr feed)).trans hOut.2.2.1,
    (by svm_frame_close : readPubkey s' (aData + AdpOff.feedOwner) = readPubkey u (ownerPtr feed)).trans hOut.2.2.2,
    by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

private theorem initAdapter_ok_preconds
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {post : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hOk : handleInitAdapter ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ adp admin percProg mkt feed rest,
      ms = adp :: admin :: percProg :: mkt :: feed :: rest ∧
      28 ≤ ix.size ∧
      adp.key ∈ sg ∧ metaIsWritable ms adp.key = true ∧
      (c.acctOrEmpty adp.key).owner = pid ∧
      validAdapterSize (c.acctOrEmpty adp.key).data.size.toUInt64 = true ∧
      (readAdapter (c.acctOrEmpty adp.key).data).magic = 0 ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat ≠ STATUS_TOMBSTONED ∧
      byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.oracleAuth.toNat ≠ Pubkey.zero ∧
      byteArrayRead ix 2 ≤ FEED_SWITCHBOARD ∧
      1 ≤ byteArrayReadU64 ix 4 ∧ byteArrayReadU64 ix 4 ≤ MAX_ORACLE_STALENESS ∧
      byteArrayReadU64 ix 12 ≤ BPS_DEN ∧ byteArrayReadU64 ix 20 ≤ BPS_DEN ∧
      (60 ≤ ix.size → byteArrayRead ix 2 = FEED_PYTH_V2 → byteArrayReadPubkey ix 28 ≠ Pubkey.zero) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))
          (c.acctOrEmpty adp.key).data.size x →
        post.mem x = (serializeTx c ms sg ix pid).mem x) ∧
      post.readU32 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + AdpOff.magic) = MAGIC_ADAPTER ∧
      post.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + AdpOff.feedType) =
        byteArrayRead ix 2 ∧
      readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + AdpOff.percProg) =
        percProg.key ∧
      readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + AdpOff.market) =
        mkt.key ∧
      readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + AdpOff.feedAccount) =
        feed.key ∧
      readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + AdpOff.feedOwner) =
        (c.acctOrEmpty feed.key).owner ∧
      post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + AdpOff.maxFeedAge) =
        byteArrayReadU64 ix 4 ∧
      post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + AdpOff.maxConfBps) =
        byteArrayReadU64 ix 12 ∧
      post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + AdpOff.fundingBpsPerStep) =
        byteArrayReadU64 ix 20 := by
  have hv := hB.valid_input pid
  have hNo := hB.2.2
  unfold handleInitAdapter at hOk
  obtain ⟨⟨n, adpP, ixS, progIdP⟩, hParse, hOk⟩ := step_parseIxOnly hOk
  rw [hv.parseIxOnly_valid] at hParse
  cases hParse
  have hSpLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  svm_symexec hOk
  have hNGe5 : 5 ≤ ms.length := length_ge_of_u64 hB (by decide) hreq
  rcases ms with _ | ⟨adp, _ | ⟨admin, _ | ⟨percProg, _ | ⟨mkt, _ | ⟨feed, rest⟩⟩⟩⟩⟩
  · simp at hNGe5
  · simp at hNGe5
  · simp at hNGe5
  · simp at hNGe5
  · simp at hNGe5
  have hIxLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hIxGe28 : 28 ≤ ix.size := by
    have h1 := UInt64.le_iff_toNat_le.mp hreq_1
    have h28 : (28 : UInt64).toNat = 28 := rfl
    rw [hIxLenNat, h28] at h1
    exact h1
  rw [hv.nextCursor_at (by simp [hSpLen])] at hcursor
  cases hcursor
  rw [hv.nextCursor_at (by simp [hSpLen])] at hcursor_1
  cases hcursor_1
  rw [hv.nextCursor_at (by simp [hSpLen])] at hcursor_2
  cases hcursor_2
  rw [hv.nextCursor_at (by simp [hSpLen])] at hcursor_3
  cases hcursor_3
  have hnd0 : ((txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg)[0]'(by simp [hSpLen])).isDup =
      false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_2.1.1.1.1
  have hnd2 : ((txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg)[2]'(by simp [hSpLen])).isDup =
      false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_2.1.1.2
  have hnd3 : ((txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg)[3]'(by simp [hSpLen])).isDup =
      false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_2.1.2
  have hnd4 : ((txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg)[4]'(by simp [hSpLen])).isDup =
      false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_2.2
  have hI0 := serializeTx_slot_info c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB (j :=
      0) (by simp) hnd0
  have hI2 := serializeTx_slot_info c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB (j :=
      2) (by simp) hnd2
  have hI3 := serializeTx_slot_info c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB (j :=
      3) (by simp) hnd3
  have hI4 := serializeTx_slot_info c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB (j :=
      4) (by simp) hnd4
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hI0 hI2 hI3 hI4
  have hAdpSg : adp.key ∈ sg := hI0.2.2.2.2.2.2.2.1.mp hreq_3
  have hAdpWrt : metaIsWritable (adp :: admin :: percProg :: mkt :: feed :: rest) adp.key = true :=
    hI0.2.2.2.2.2.2.2.2.1.mp hreq_4
  have hAdpOwn : (c.acctOrEmpty adp.key).owner = pid := by
    have hProg := serializeTx_progId_eq c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB
    rw [hI0.2.2.2.2.1, hProg] at hreq_5
    exact hreq_5
  have hAdpSzEq : (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty adp.key).data.size := hI0.2.2.2.2.2.2.1
  have hAdpValidSz : validAdapterSize (c.acctOrEmpty adp.key).data.size.toUInt64 = true := by
    simpa [hAdpSzEq, Nat.toUInt64] using hreq_6
  have hAdpSzCases : (c.acctOrEmpty adp.key).data.size = 312 ∨
      (c.acctOrEmpty adp.key).data.size = 328 :=
    validAdapterSize_cases (by
        have := hI0.2.1
        omega) (by simpa [hAdpSzEq] using hreq_6)
  have hAdpMagic0 : (readAdapter (c.acctOrEmpty adp.key).data).magic = 0 := by
    have hR := serializeTx_slot_readU32 c (adp :: admin :: percProg :: mkt :: feed :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 0 (by
        simp only [List.getElem_cons_zero]
        omega)
    simpa [readAdapter, AdpOff.magic] using hR.symm.trans hreq_7
  have hMktOwn : (c.acctOrEmpty mkt.key).owner = percProg.key := by
    rw [hI3.2.2.2.2.1, hI2.2.2.2.1] at hreq_8
    exact hreq_8
  have hMktSz : (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat := by
    rw [hI3.2.2.2.2.2.2.1] at hreq_9
    have hT := congrArg UInt64.toNat hreq_9
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        have := hI3.2.1
        omega)] at hT
    exact hT
  have hMktMagic : byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET := by
    have hR := serializeTx_slot_readU32 c (adp :: admin :: percProg :: mkt :: feed :: rest)
      sg ix pid hB (j := 3) (by simp) hnd3 MktOff.magic.toNat (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using hR.symm.trans hreq_10
  have hMktStat : byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat ≠ STATUS_TOMBSTONED := by
    have hR := serializeTx_slot_readU8 c (adp :: admin :: percProg :: mkt :: feed :: rest)
      sg ix pid hB (j := 3) (by simp) hnd3 MktOff.status.toNat (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
    exact fun hc => hreq_11 (hR.trans hc)
  have hMktOa : byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.oracleAuth.toNat ≠ Pubkey.zero := by
    have hR := serializeTx_slot_readPubkey c (adp :: admin :: percProg :: mkt :: feed :: rest)
      sg ix pid hB (j := 3) (by simp) hnd3 MktOff.oracleAuth.toNat (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
    rw [← hR]
    unfold readPubkey
    exact (u64_or4_ne_zero_iff _ _ _ _).mp (by
      simpa [MktOff.oracleAuth, UInt64.add_assoc] using hreq_12)
  have hFtEq : (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 2) =
      byteArrayRead ix 2 := ix_readU8 (pid := pid) hB (off := 2) (by omega)
  have hAgeEq : (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 4) =
      byteArrayReadU64 ix 4 := ix_readU64 (pid := pid) hB (off := 4) (by omega)
  have hConfEq : (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 12) =
      byteArrayReadU64 ix 12 := ix_readU64 (pid := pid) hB (off := 12) (by omega)
  have hFundEq : (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 20) =
      byteArrayReadU64 ix 20 := ix_readU64 (pid := pid) hB (off := 20) (by omega)
  have hFtLe : byteArrayRead ix 2 ≤ FEED_SWITCHBOARD := hFtEq ▸ hreq_13
  have hAgeGe1 : 1 ≤ byteArrayReadU64 ix 4 := hAgeEq ▸ hreq_14.1.1.1
  have hAgeLe : byteArrayReadU64 ix 4 ≤ MAX_ORACLE_STALENESS := hAgeEq ▸ hreq_14.1.1.2
  have hConfLe : byteArrayReadU64 ix 12 ≤ BPS_DEN := hConfEq ▸ hreq_14.1.2
  have hFundLe : byteArrayReadU64 ix 20 ≤ BPS_DEN := hFundEq ▸ hreq_14.2
  have hPythAndSuffix :
      (60 ≤ ix.size → byteArrayRead ix 2 = FEED_PYTH_V2 → byteArrayReadPubkey ix 28 ≠ Pubkey.zero) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0))
          (c.acctOrEmpty adp.key).data.size x →
        post.mem x = (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).mem x) ∧
      post.readU32 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.magic) = MAGIC_ADAPTER ∧
      post.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.feedType) =
        byteArrayRead ix 2 ∧
      readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.percProg) =
        percProg.key ∧
      readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.market) =
        mkt.key ∧
      readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.feedAccount) =
        feed.key ∧
      readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.feedOwner) =
        (c.acctOrEmpty feed.key).owner ∧
      post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.maxFeedAge) =
        byteArrayReadU64 ix 4 ∧
      post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.maxConfBps) =
        byteArrayReadU64 ix 12 ∧
      post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.fundingBpsPerStep) =
        byteArrayReadU64 ix 20 := by
    have hD0 := dataPtr_toNat_of_lt (a :=
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) (by omega)
    have hLenEq : (UInt64.ofNat (c.acctOrEmpty adp.key).data.size).toNat =
        (c.acctOrEmpty adp.key).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdpLenCases : UInt64.ofNat (c.acctOrEmpty adp.key).data.size = AdpOff.size ∨
        UInt64.ofNat (c.acctOrEmpty adp.key).data.size = AdpOff.hybridSize := by
      rcases hAdpSzCases with h1 | h2
      · left
        rw [h1]
        rfl
      · right
        rw [h2]
        rfl
    have hDisjSlot : ∀ (j : Nat) (hj : j < (adp :: admin :: percProg :: mkt :: feed :: rest).length) (hne : 0 ≠ j)
        (hndj : ((txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg)[j]'(hSpLen ▸ hj)).isDup = false)
        (off len : Nat) (hOff : off + len ≤ 88),
        spansDisjoint (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0))
          (UInt64.ofNat (c.acctOrEmpty adp.key).data.size)
          (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) j +
              UInt64.ofNat off) (UInt64.ofNat len) := by
      intro j hj hne hndj off len hOff
      have hDj := serializeTx_nonDup_disj_slots c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB
          (by simp) hj hne hnd0 hndj
      have hIj := serializeTx_slot_info c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB hj hndj
      have hPjOff : (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) j +
          UInt64.ofNat off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) j).toNat + off := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hLenJ : (UInt64.ofNat len).toNat = len := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      simp only [List.getElem_cons_zero] at hDj
      unfold spansDisjoint
      rw [hD0, hLenEq, hPjOff, hLenJ]
      rcases hDj with h1 | h2
      · left
        omega
      · right
        omega
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hK2 := keyPtr_toNat_of_lt (a :=
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 2) (by omega)
    have hK3 := keyPtr_toNat_of_lt (a :=
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 3) (by omega)
    have hK4 := keyPtr_toNat_of_lt (a :=
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 4) (by omega)
    have hO4 := ownerPtr_toNat_of_lt (a :=
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 4) (by omega)
    have hSuffixOf : ∀ {u : SvmState},
        u = serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid →
        (do
          CPI.zeroWords (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) 0
            (UInt64.ofNat (c.acctOrEmpty adp.key).data.size >>> 3)
          let mut flags : UInt8 := 0
          if UInt64.ofNat ix.size >= 60 then
            pubkeyCopy (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.feedId)
              (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 28)
            flags := flags ||| FLAG_PIN_FID
          if UInt64.ofNat (adp :: admin :: percProg :: mkt :: feed :: rest).length >= 6 then
            SolanaM.require
              ((serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU8
                (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 +
                    3) <= FEED_SWITCHBOARD)
              OErr.badFeedFormat
            let qFeed ← AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 4)
            SolanaM.require ((← rawLoadU8 qFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
            pubkeyCopy (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.quoteFeed)
              (AccountView.keyPtr qFeed)
            pubkeyCopy (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.quoteFeedOwner)
              (AccountView.ownerPtr qFeed)
            flags := flags ||| FLAG_HAS_QUOTE
            if UInt64.ofNat ix.size >= 92 then
              let qf0 ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8) 60
              let qf1 ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8) 68
              let qf2 ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8) 76
              let qf3 ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8) 84
              if (qf0 ||| qf1 ||| qf2 ||| qf3) != 0 then
                pubkeyCopy (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                    (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.quoteFeedId)
                  (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 60)
                flags := flags ||| FLAG_PIN_QFID
          if UInt64.ofNat ix.size >= 117 then
            let hybridAh  ← loadU8  (afterAccsPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8) 92
            let alphaBps  ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8) 93
            let maxDevBps ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8) 101
            let initEwma  ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8) 109
            SolanaM.require (alphaBps <= BPS_DEN && maxDevBps <= BPS_DEN && initEwma <= MAX_PRICE)
              PErr.invalidParams
            SolanaM.require (alphaBps > 0 || hybridAh != 0) PErr.invalidParams
            if hybridAh != 0 then
              SolanaM.require (UInt64.ofNat (c.acctOrEmpty adp.key).data.size == AdpOff.hybridSize)
                Err.invalidAccountData
              flags := flags ||| FLAG_HYBRID_AH
            storeU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.ewmaAlphaBps alphaBps
            storeU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.ewmaMaxDevBps maxDevBps
            storeU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.ewmaPrice initEwma
          storeU32 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.magic MAGIC_ADAPTER
          storeU8  (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.pdaBump
            ((serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU8
                (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 1))
          storeU8  (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.feedType
            ((serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU8
                (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 2))
          storeU8  (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.quoteFeedType
            ((serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU8
                (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 3))
          storeU8  (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.flags flags
          pubkeyCopy (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.percProg)
            (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 2))
          pubkeyCopy (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.market)
            (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 3))
          pubkeyCopy (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.feedAccount)
            (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 4))
          pubkeyCopy (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.feedOwner)
            (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 4))
          storeU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.maxFeedAge
            ((serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU64
                (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 4))
          storeU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.maxConfBps
            ((serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU64
                (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 12))
          storeU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0)) AdpOff.fundingBpsPerStep
            ((serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).readU64
                (afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8 + 20)))
          u = .ok () post →
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0))
            (c.acctOrEmpty adp.key).data.size x →
          post.mem x = (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).mem x) ∧
        post.readU32 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.magic) = MAGIC_ADAPTER ∧
        post.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.feedType) =
          byteArrayRead ix 2 ∧
        readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.percProg) =
          percProg.key ∧
        readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.market) =
          mkt.key ∧
        readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.feedAccount) =
          feed.key ∧
        readPubkey post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.feedOwner) =
          (c.acctOrEmpty feed.key).owner ∧
        post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.maxFeedAge) =
          byteArrayReadU64 ix 4 ∧
        post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.maxConfBps) =
          byteArrayReadU64 ix 12 ∧
        post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) + AdpOff.fundingBpsPerStep) =
          byteArrayReadU64 ix 20 := by
      rintro _ rfl hS
      have hSp : (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).stackSp.toNat <
          ACC_MEM_LO.toNat := by
        simp [serializeTx, STACK_MEM_HI, ACC_MEM_LO]
      have hValidA : SpanValid
          (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0))
          (UInt64.ofNat (c.acctOrEmpty adp.key).data.size) := by
        have hStLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        exact ⟨by omega, by omega⟩
      obtain ⟨hFr, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        initAdapter_writes_and_post
          (ix := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) + 8,
            UInt64.ofNat ix.size⟩)
          hSp hValidA hAdpLenCases
          (hDisjSlot 2 (by simp) (by decide) hnd2 8 32 (by decide))
          (hDisjSlot 3 (by simp) (by decide) hnd3 8 32 (by decide))
          (hDisjSlot 4 (by simp) (by decide) hnd4 8 32 (by decide))
          (hDisjSlot 4 (by simp) (by decide) hnd4 40 32 (by decide))
          (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hS
      rw [hLenEq] at hFr
      rw [hFtEq] at h2
      rw [hI2.2.2.2.1] at h3
      rw [hI3.2.2.2.1] at h4
      rw [hI4.2.2.2.1] at h5
      rw [hI4.2.2.2.2.1] at h6
      rw [hAgeEq] at h7
      rw [hConfEq] at h8
      rw [hFundEq] at h9
      exact ⟨hFr, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [hAdpSzEq, hSpLen] at hOk
    split at hOk
    · obtain ⟨_, _, hf0, hOk⟩ := step_bind hOk
      cases hf0
      obtain ⟨_, _, hf1, hOk⟩ := step_bind hOk
      cases hf1
      obtain ⟨_, _, hf2, hOk⟩ := step_bind hOk
      cases hf2
      obtain ⟨_, _, hf3, hOk⟩ := step_bind hOk
      cases hf3
      obtain ⟨_, wMid, hFidReq, hOk⟩ := step_bind hOk
      unfold SolanaM.require at hFidReq
      split at hFidReq
      · rename_i hFidNz
        cases hFidReq
        refine ⟨fun h60 _ => ?_, hSuffixOf rfl hOk⟩
        have hR := ix_readPubkey (pid := pid) hB (off := 28) (by omega)
        rw [← hR]
        unfold readPubkey
        exact (u64_or4_ne_zero_iff _ _ _ _).mp (by
          simpa [UInt64.add_assoc, bne_iff_ne] using hFidNz)
      · cases hFidReq
    · rename_i hCond
      refine ⟨fun h60 hPy => False.elim (hCond ?_), hSuffixOf rfl hOk⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨UInt64.le_iff_toNat_le.mpr (by
          rw [hIxLenNat]
          exact h60), hFtEq.trans hPy⟩
  exact ⟨adp, admin, percProg, mkt, feed, rest, rfl, hIxGe28, hAdpSg, hAdpWrt,
    hAdpOwn, hAdpValidSz, hAdpMagic0, hMktOwn, hMktSz, hMktMagic, hMktStat, hMktOa,
    hFtLe, hAgeGe1, hAgeLe, hConfLe, hFundLe, hPythAndSuffix⟩

theorem adapterInitAuthAndPin_proved : AdapterInitAuthAndPin := by
  intro c pid ms sg ix hB hLive hPos hOp0 hOk
  obtain ⟨post, hDisp⟩ := succeeded_ok hOk
  have hD := dispatch_with_eq_op (pid := pid) (cpiH := defaultCpiHandler) hB hPos
  simp only [hOp0, beq_self_eq_true, ↓reduceIte] at hD
  have hInit : handleInitAdapter ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    have hD' : Percolator.OracleAdapter.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
        handleInitAdapter ACC_MEM_LO (serializeTx c ms sg ix pid) := by
      simpa [serializeTx] using hD
    rw [← hD']
    exact hDisp
  obtain ⟨adp, admin, percProg, mkt, feed, rest, rfl, hIx28, hSg, hWrt, hOwn, hVSz,
    hMag0, hMktOwn, hMktSz, hMktMag, hMktStat, hMktOa, hFtLe, hAge1, hAgeLe, hConfLe, hFundLe,
    hPyth, hFrame, hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9⟩ := initAdapter_ok_preconds hB hInit
  have hSpLen : (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg).length =
      (adp :: admin :: percProg :: mkt :: feed :: rest).length := txAccSpecs_length c _ sg
  have hnd0 : ((txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg)[0]'(by simp [hSpLen])).isDup =
      false := rfl
  have hI0 := serializeTx_slot_info c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB (j :=
      0) (by simp) hnd0
  simp only [List.getElem_cons_zero] at hI0
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAdpSzCases : (c.acctOrEmpty adp.key).data.size = 312 ∨
      (c.acctOrEmpty adp.key).data.size = 328 :=
    validAdapterSize_cases (by
        have := hI0.2.1
        omega) (by simpa [Nat.toUInt64] using hVSz)
  obtain ⟨adp0, hAdpSome⟩ := some_of_size_pos (n := (c.acctOrEmpty adp.key).data.size) (by omega) rfl
  have hOrAdp : c.acctOrEmpty adp.key = adp0 := by simp [Chain.acctOrEmpty, hAdpSome]
  have hD0 := dataPtr_toNat_of_lt (a :=
      accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0) (by omega)
  have hHeaderUnch : ∀ (off len : Nat), off + len ≤ 88 →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0 + UInt64.ofNat off) len x →
      post.mem x = (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).mem x := by
    intro off len hOff x hx
    have hPOff : (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0 +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0).toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold inSpanNat at hx
    apply hFrame x (by omega)
    intro hIn
    unfold inSpanNat at hIn
    omega
  have hLamNz : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c
      (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0 + ABI.accLamportsOffset) ≠ 0 := by
    rw [commitTx_slot_lamports_of_mem_agree c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid post hB
        (j := 0) (by simp) hnd0
      (fun x hlo hhi => hFrame x (by
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have hP72 : (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0 +
            ABI.accLamportsOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) 0).toNat + 72 :=
          u64_add_toNat_noWrap (by omega)
        omega) (fun hIn => by
        unfold inSpanNat at hIn
        omega))]
    simp only [List.getElem_cons_zero, hOrAdp]
    exact hLive adp.key hWrt adp0 hAdpSome
  obtain ⟨a', hCommitAdp, _, _, _, hRB8, _, hRB32, hRB64, hRBPk⟩ :=
    commitTx_writable_slot_read c
        (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid post adp.key adp0 hB hAdpSome 0 (by simp) rfl
      hnd0 hWrt hLamNz (hHeaderUnch 40 32 (by decide)) (hHeaderUnch 80 8 (by decide))
  have hRunEq : runAdapter c pid (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix =
      commitTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg post := by
    simp [runAdapter, executeChainTxn, hDisp]
  have hOtherPres : ∀ k, k ≠ adp.key →
      (runAdapter c pid (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix).accts k = c.accts k := by
    intro k hNe
    rw [hRunEq]
    have hDisjK : ∀ (j : Nat) (hj : j < (adp :: admin :: percProg :: mkt :: feed :: rest).length),
        ((adp :: admin :: percProg :: mkt :: feed :: rest)[j]'hj).key = k →
        ((txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg)[j]'(hSpLen ▸ hj)).isDup = false →
        ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) j + 40)
          (48 + (c.acctOrEmpty k).data.size) x →
        post.mem x = (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid).mem x := by
      intro j hj hkj hndj x hx
      have hjNe0 : 0 ≠ j := by
        intro h0
        subst h0
        exact hNe hkj.symm
      have hIj := serializeTx_slot_info c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB hj hndj
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) j).toNat + 40 :=
        u64_add_toNat_noWrap (by omega)
      unfold inSpanNat at hx
      apply hFrame x (by omega)
      intro hIn0
      have hDj := serializeTx_nonDup_disj_slots c (adp :: admin :: percProg :: mkt :: feed :: rest)
        sg ix pid hB (by simp) hj hjNe0 hnd0 hndj
      simp only [List.getElem_cons_zero] at hDj
      rw [hkj] at hDj
      unfold inSpanNat at hIn0
      rcases hDj with h1 | h2
      · omega
      · omega
    cases hCk : c.accts k with
    | some ak =>
      have hOrK : c.acctOrEmpty k = ak := by simp [Chain.acctOrEmpty, hCk]
      exact commitTx_acct_unchanged_of_mem_agree c
          (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid post k ak hB hCk
        (fun hW => hLive k hW ak hCk)
        (fun j hj hkj hndj x hx => hDisjK j hj hkj hndj x (by
            rw [hOrK]
            exact hx))
    | none =>
      by_cases hWk : metaIsWritable (adp :: admin :: percProg :: mkt :: feed :: rest) k = true
      · obtain ⟨j, hj, hkj, hndj, _⟩ :=
          commitTx_writable_slot c (adp :: admin :: percProg :: mkt :: feed :: rest) sg post hWk
        have hLam0 : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: admin :: percProg :: mkt :: feed :: rest) sg) j + ABI.accLamportsOffset) = 0 := by
          rw [commitTx_slot_lamports_of_mem_agree c
              (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid post hB hj hndj (fun x hlo hhi =>
            hDisjK j hj hkj hndj x (by
              have hIj := serializeTx_slot_info c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid hB hj hndj
              have h40 : (40 : UInt64).toNat = 40 := rfl
              have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) j +
                  40).toNat =
                  (accPtr ACC_MEM_LO (txAccSpecs c (adp :: admin :: percProg :: mkt :: feed :: rest) sg) j).toNat +
                      40 :=
                u64_add_toNat_noWrap (by omega)
              unfold inSpanNat
              omega))]
          simp [hkj, Chain.acctOrEmpty, hCk]
        exact commitTx_slot_reaped c (adp :: admin :: percProg :: mkt :: feed :: rest) sg post hWk hj hkj hndj hLam0
      · rw [commitTx_readOnly_eq c (adp :: admin :: percProg :: mkt :: feed :: rest) sg post
          (Bool.eq_false_iff.mpr hWk), hCk]
  have hAdpSz312 : 312 ≤ adp0.data.size := by
    rw [← hOrAdp]
    omega
  refine ⟨adp, admin, percProg, mkt, feed, rest, a', rfl, hIx28, hSg, hWrt, hOwn, hVSz, hMag0,
    hMktOwn, hMktSz, hMktMag, hMktStat, hMktOa, hFtLe, hAge1, hAgeLe, hConfLe, hFundLe, hPyth,
    by
        rw [hRunEq]
        exact hCommitAdp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hOtherPres⟩
  · simpa [readAdapter, AdpOff.magic] using (hRB32 0 (by omega)).trans hP1
  · simpa [readAdapter, AdpOff.feedType] using (hRB8 5 (by omega)).trans hP2
  · simpa [readAdapter, AdpOff.percProg] using (hRBPk 8 (by omega)).trans hP3
  · simpa [readAdapter, AdpOff.market] using (hRBPk 40 (by omega)).trans hP4
  · simpa [readAdapter, AdpOff.feedAccount] using (hRBPk 72 (by omega)).trans hP5
  · simpa [readAdapter, AdpOff.feedOwner] using (hRBPk 128 (by omega)).trans hP6
  · simpa [readAdapter, AdpOff.maxFeedAge] using (hRB64 104 (by omega)).trans hP7
  · simpa [readAdapter, AdpOff.maxConfBps] using (hRB64 112 (by omega)).trans hP8
  · simpa [readAdapter, AdpOff.fundingBpsPerStep] using (hRB64 120 (by omega)).trans hP9

theorem adapterInitRejectsBadAuthOrParams_proved : AdapterInitRejectsBadAuthOrParams := by
  dsimp only [AdapterInitRejectsBadAuthOrParams]
  intro c pid adp admin percProg mkt feed rest sg ix hB hIx28 hOp0 hBad
  cases hStep : Percolator.OracleAdapter.dispatch ACC_MEM_LO
      (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid) with
  | err e t => exact exec_err_accts hStep
  | ok u post =>
    cases u
    have hD := dispatch_with_eq_op (pid := pid) (cpiH := defaultCpiHandler) hB (by omega)
    simp only [hOp0, beq_self_eq_true, ↓reduceIte] at hD
    have hInit : handleInitAdapter ACC_MEM_LO
        (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid) = .ok () post := by
      have hD' : Percolator.OracleAdapter.dispatch ACC_MEM_LO
            (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid) =
          handleInitAdapter ACC_MEM_LO
            (serializeTx c (adp :: admin :: percProg :: mkt :: feed :: rest) sg ix pid) := by
        simpa [serializeTx] using hD
      rw [← hD']
      exact hStep
    obtain ⟨adp', _, _, _, _, _, hMsEq, _, hSg, _, _, _, hMag0, _, _, _, _, _,
      hFtLe, hAge1, hAgeLe, _⟩ := initAdapter_ok_preconds hB hInit
    injection hMsEq with hAdpEq _
    subst hAdpEq
    rcases hBad with hNoSg | hMagNz | hAge0 | hAgeHi | hFtHi
    · exact False.elim (hNoSg hSg)
    · exact False.elim (hMagNz hMag0)
    · rw [hAge0] at hAge1
      exact False.elim (absurd hAge1 (by decide))
    · exact False.elim (absurd (UInt64.lt_of_lt_of_le hAgeHi hAgeLe) (UInt64.lt_irrefl _))
    · exact False.elim (absurd (UInt8.lt_of_lt_of_le hFtHi hFtLe) (UInt8.lt_irrefl _))

end Percolator.Oracles.Proofs
