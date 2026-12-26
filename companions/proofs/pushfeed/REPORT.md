# PushFeed verify report (job 1222-044710-593a)

**About version 1.1 (512 B feeds, magic "FEED"). For the program that is deployed (version 2) read `docs/pushfeed-spec.md`, "Version 2".**

Program: `Companions/PushFeed.lean` v1.1, identical to the lead's 662cfbd69 (sha256 4575b9cd…, committed here as c94141ef6
on the lead's instruction; not edited by me). Model: `Companions/PushFeedModel.lean` (unchanged).
Proofs: `Companions/PushFeedVerify.lean` (one file, 5473 lines, 0 `sorry`).

Evidence for every PROVEN line below:
- `cd companions && lake env lean Companions/PushFeedVerify.lean` → exit 0, no
  errors. The only output is the nine `#eval` lines of the concrete-run witnesses.
- `#print axioms` was run on every top theorem in a scratch copy. Each output is quoted below, and none lists `sorryAx`.
  Only propext, Classical.choice and Quot.sound appear.
- Lead's check: see the end of this file.

Answer to the question: yes. Every obligation is proved as stated, and the handlers and loops satisfy L1–L5 and H1–H6.
No counterexample to any obligation was found.
Two findings for the council (§ Observations) do not break an obligation:
- RemoveKey may leave `k > nLive`. This is allowed by the brief and by design.
- Toly's parser returns `ok (0, 0)` on a paused record when `allowStale = true`.

Status overview:

| Obligation | Status | Main theorem(s) |
|---|---|---|
| L1 | PROVEN | countsU_eq |
| L2 | PROVEN | withinU_eq |
| L3 | PROVEN (stronger: also replay / same-slot / policy facts) | skipCode_zero |
| L4 | PROVEN | cntLeLoop_ok, medLoop_ok, minLoop_ok, lowerMedianU_ok, minLoop_from_first, collectLoop_ok, bandLoop_ok |
| L5 | PROVEN | aggregateFeed_refines |
| H1 | PROVEN | post_requires_key (+ post_requires_key_active) |
| H2 | PROVEN (disarm in `t` under one runtime bound, ASSUMED) | pause_pauser_disarms |
| H3 | PROVEN (+ parser consequence, with the allowStale nuance) | pause_zeroes_record, paused_record_refused(_zero) |
| H4 | PROVEN in the brief's "state as" form | propose_sets_effective (H4a), apply_needs_delay (H4b) |
| H5 | PROVEN per handler (some layout hypotheses ASSUMED; RemoveKey exempt from k ≤ nLive as in the brief) | initSet_keys, initSet_distinct, apply_set_keys, tighten_keys, revertTighten_keys, removeKey_keys |
| H6 | PROVEN, full handler (not just the fallback) | post_frame (+ postChain_ok, postOne_frame, aggregateFeed_frame) |

Non-vacuity, two kinds:
- (a) Kernel-checked `example`s/theorems (PROVEN) for every pure and loop-level theorem and for L5 (all hypotheses jointly
  satisfied in a concrete all-zero state, via the totality lemmas `*_total`).
- (b) For the handler theorems (H1–H6), `#eval` runs of the handlers on transactions serialized by lean-svm's `serializeTx`
  (TESTED class, not a kernel proof). All nine return `ok`, so each theorem's success hypothesis is satisfiable.
  Output from the typecheck run, PushFeedVerify.lean:5464-5472:
```
"ok stackSp=12884901888 feedCursor=17179890504 price=100 conf=1 publishSlot=12 lastAggSlot=12 aggCount=1"   -- Post (H1, H6)
"ok armed0 1->0 paused=1 price 100->0 publishSlot 12->0"                                                    -- SetPause by pauser 0 (H2, H3)
"ok pKind=1 pIdx=4 pPropose=1000 pEffective=217000"                                                         -- Propose AddKey (H4a)
"ok nLive=5 k=3 key4.live=1 key4.w0=24 pKind=0 pEffective=0"                                                -- Apply AddKey (H4b, H5)
"ok nLive=4 k=3 prev.k=3 pKind=0"                                                                           -- Apply SetParams (H4b, H5)
"ok magic=1413829456 nLive=3 k=2 live=[1, 1, 1, 0, 0, 0, 0, 0] keys.w0=[20, 21, 22]"                        -- InitSet (H5)
"ok nLive=4 k=3 prev.k=3"                                                                                   -- Tighten (H5)
"ok nLive=4 k=3 prev.k=3"                                                                                   -- RevertTighten (H5)
"ok nLive 4->3 k=3 key0.live 1->0"                                                                          -- RemoveKey (H5)
```
In the Post run, `stackSp = 0x300000000 ≥ 40 + 352·28` and the first feed's cursor `0x400005148 ≥ stackSp`, with room for 30 strides.
So post_frame's layout hypotheses hold there too.

---
## L1 `countsU_eq` — PROVEN

`countsU_eq` — Companions/PushFeedVerify.lean:61 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem countsU_eq (live : UInt8) (activeFrom keyGen price conf pubTime postSlot postGen nowSlot nowTs maxAgeSlots maxAgeSecs
    confCap : UInt64) (k bandBps : Nat) (honest : Bool) (hcap : confCap.toNat ≤ 10000) :
    countsU live activeFrom keyGen price conf pubTime postSlot postGen nowSlot nowTs maxAgeSlots maxAgeSecs confCap =
    PushFeedModel.counts
      { k := k, bandBps := bandBps, confCapBps := confCap.toNat, maxAgeSlots := maxAgeSlots.toNat, maxAgeSecs := maxAgeSecs.toNat }
      { slot := nowSlot.toNat, ts := nowTs.toNat }
      { live := live == 1, activeFrom := activeFrom.toNat, gen := keyGen.toNat }
      { price := price.toNat, conf := conf.toNat, pubTime := pubTime.toNat, postSlot := postSlot.toNat, gen := postGen.toNat,
        honest := honest }
```

- Witness: PushFeedVerify.lean:5252-5253. `countsU 1 0 3 100 1 5 10 3 12 7 10 10 100 = true` (by `decide`) and the theorem
  instantiated at those values with `confCap = 100`.
- ASSUMED: `hcap : confCap ≤ 10^4`. The program enforces the stronger `confCapBps ≤ 100` (CONFCAP_MAX, PushFeed.lean:51) through
  `requireCanon` (PushFeed.lean:318, `paramsCanon` :243) wherever params are written: InitSet :855, Propose SetParams :942,
  Apply SetParams :1015, Tighten :1124, RevertTighten :1152.
- Coverage: all inputs. `k`, `bandBps` and the ghost `honest` are free.

## L2 `withinU_eq` — PROVEN

`withinU_eq` — Companions/PushFeedVerify.lean:95 — axioms `[propext, Quot.sound]`

```lean
theorem withinU_eq (band m x : UInt64) (hm : m.toNat ≤ 1000000000000) (hx : x.toNat ≤ 1000000000000)
    (hb : band.toNat ≤ 10000) :
    withinU band m x = PushFeedModel.within band.toNat m.toNat x.toNat
```

- Witness: :5256-5257 (`withinU 100 100 101 = true`; theorem at those values).
- ASSUMED: `m, x ≤ MAX_PRICE` holds for counted posts (`countsU` checks `price ≤ MAX_PRICE`, PushFeed.lean:235). Inside L5 it is
  discharged from that check. `band ≤ 10^4` holds by canon (BAND_MAX = 100, :49, via `requireCanon` as in L1).

## L3 `skipCode` facts — PROVEN

`skipCode_zero` — Companions/PushFeedVerify.lean:125 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem skipCode_zero (price conf pubTime nowSlot nowTs cap fut ageS : UInt64) (sameGen : Bool) (oldPub oldSlot : UInt64)
    (tag ptag : UInt32) (h : skipCode price conf pubTime nowSlot nowTs cap fut ageS sameGen oldPub oldSlot tag ptag = 0) :
    0 < price.toNat ∧ price.toNat ≤ PushFeedModel.MAX_PRICE ∧ conf.toNat * 10000 ≤ cap.toNat * price.toNat ∧
    pubTime.toNat ≤ nowTs.toNat + fut.toNat ∧ nowTs.toNat ≤ pubTime.toNat + ageS.toNat ∧
    (sameGen = true → oldPub.toNat ≤ pubTime.toNat ∧ oldSlot.toNat < nowSlot.toNat) ∧ tag = ptag
```

- Stronger than the brief: no bound on `cap`, `ts` or `fut` is needed. It also gives the replay / same-slot / policy-tag facts.
- Witness: :5260-5261 (`skipCode 100 1 5 12 7 100 10 10 false 0 0 0 0 = 0`; theorem at those values).
- ASSUMED: none.

## L4 loop links — PROVEN

Views: `wAt`/`listAt` (scratch arrays, :752-755), `keysView`/`postsView`/`paramsView` (:1007-1018), `collected`, `bandSet`, `triAt`, `pairAt`.

`cntLeLoop_ok` — Companions/PushFeedVerify.lean:802 — axioms `[propext, Quot.sound]`

```lean
theorem cntLeLoop_ok (arr : Ptr) (n v i acc : UInt64) {r : UInt64} {s s' : SvmState} (hn : n.toNat ≤ 8)
    (hi : i.toNat ≤ n.toNat) (ha : acc.toNat ≤ i.toNat) (h : cntLeLoop arr n v i acc s = .ok r s') :
    s' = s ∧ r.toNat = acc.toNat + cntLe ((listAt s arr n.toNat).drop i.toNat) v.toNat
```

`medLoop_ok` — Companions/PushFeedVerify.lean:834 — axioms `[propext, Quot.sound]`

```lean
theorem medLoop_ok (arr : Ptr) (n need i best : UInt64) {r : UInt64} {s s' : SvmState} (hn : n.toNat ≤ 8)
    (hi : i.toNat ≤ n.toNat) (h : medLoop arr n need i best s = .ok r s') :
    s' = s ∧ r.toNat = ((listAt s arr n.toNat).drop i.toNat).foldl (medStep (listAt s arr n.toNat) need.toNat) best.toNat
```

`minLoop_ok` — Companions/PushFeedVerify.lean:870 — axioms `[propext, Quot.sound]`

```lean
theorem minLoop_ok (arr : Ptr) (n i best : UInt64) {r : UInt64} {s s' : SvmState} (hn : n.toNat ≤ 8)
    (hi : i.toNat ≤ n.toNat) (h : minLoop arr n i best s = .ok r s') :
    s' = s ∧ r.toNat = ((listAt s arr n.toNat).drop i.toNat).foldl min best.toNat
```

`lowerMedianU_ok` — Companions/PushFeedVerify.lean:945 — axioms `[propext, Quot.sound]`

```lean
theorem lowerMedianU_ok (arr : Ptr) (n : UInt64) {r : UInt64} {s s' : SvmState} (hn : n.toNat ≤ 8) (hn1 : 1 ≤ n.toNat)
    (h : lowerMedianU arr n s = .ok r s') : s' = s ∧ r.toNat = lowerMedian (listAt s arr n.toNat)
```

`minLoop_from_first` — Companions/PushFeedVerify.lean:972 — axioms `[propext, Quot.sound]`

```lean
theorem minLoop_from_first (arr : Ptr) (n : UInt64) {r : UInt64} {s s' : SvmState} (hn : n.toNat ≤ 8) (hn1 : 1 ≤ n.toNat)
    (h : minLoop arr n 1 (s.readU64 arr) s = .ok r s') : s' = s ∧ r.toNat = minOf (listAt s arr n.toNat)
```

`collectLoop_ok` — Companions/PushFeedVerify.lean:1199 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem collectLoop_ok (sd fd buf : Ptr) (hon : Nat → Bool) (s0 : SvmState) (i nF : UInt64) {r : UInt64} {s s' : SvmState}
    (hi : i.toNat ≤ 8) (hnF : nF.toNat ≤ i.toNat)
    (hcap : (s0.readU64 (sd + (SetOff.params + ParOff.confCapBps))).toNat ≤ 10000)
    (hdis : ∀ x, WSpan buf 192 x → ¬ WSpan sd 640 x ∧ ¬ WSpan fd 512 x)
    (hf0 : Frame s0 s (WSpan buf 192))
    (h : collectLoop sd fd buf i nF s = .ok r s') :
    Frame s0 s' (WSpan buf 192) ∧ r.toNat = nF.toNat + (collected s0 sd fd buf hon i.toNat).length ∧
    (List.range r.toNat).map (triAt s' buf) =
      (List.range nF.toNat).map (triAt s buf) ++ (collected s0 sd fd buf hon i.toNat).map triOf
```

`bandLoop_ok` — Companions/PushFeedVerify.lean:1301 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem bandLoop_ok (buf : Ptr) (s0 : SvmState) (n i nA : UInt64) {r : UInt64} {s s' : SvmState}
    (hn : n.toNat ≤ 8) (hi : i.toNat ≤ n.toNat) (hnA : nA.toNat ≤ i.toNat)
    (hm : (s0.readU64 (buf + Scr.med)).toNat ≤ 1000000000000) (hb : (s0.readU64 (buf + Scr.band)).toNat ≤ 10000)
    (hx : ∀ j, j < n.toNat → wAt s0 (buf + Scr.prices) j ≤ 1000000000000)
    (hf0 : Frame s0 s (WSpan (buf + Scr.aConfs) 128))
    (h : bandLoop buf n i nA s = .ok r s') :
    Frame s0 s' (WSpan (buf + Scr.aConfs) 128) ∧ r.toNat = nA.toNat + (bandSet s0 buf n.toNat i.toNat).length ∧
    (List.range r.toNat).map (pairAt s' buf) =
      (List.range nA.toNat).map (pairAt s buf) ++ (bandSet s0 buf n.toNat i.toNat).map (fun t => (t.2.1, t.2.2))
```

- Index facts: `slotOff_toNat` (`(j &&& 7)·8 = 8j` for `j < 8`) and `keyEnt_off_toNat` / `postEnt_off_toNat` (`i &&& 7`) are proved,
  not assumed.
- Witnesses (:5264-5306): each loop link's hypotheses hold jointly in the all-zero state `zst` with concrete pointers. The
  loops are total (`cntLeLoop_total`, `medLoop_total`, `minLoop_total`, `lowerMedianU_total`, `collectLoop_total`,
  `bandLoop_total`, :5165-5220). `wit_disjoint` (:5280) gives the scratch/account disjointness for `collectLoop_ok`.
- ASSUMED (loop-entry hypotheses; inside L5 every one is discharged from L5's own hypotheses):
  - `n ≤ 8`, `1 ≤ n`, index bounds: established by `aggregateFeed`.
  - `collectLoop_ok`: `hdis` (the 192 B scratch is disjoint from the set's 640 B and the feed's 512 B) and `hcap`.
  - `bandLoop_ok`: `hm`, `hb`, `hx` (median, band and prices within bounds).

## L5 `aggregateFeed_refines` — PROVEN

`aggregateFeed_refines` — Companions/PushFeedVerify.lean:1559 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem aggregateFeed_refines (sd fd : Ptr) (nowSlot nowTs : UInt64) (hon : Nat → Bool) {r : UInt64} {s t : SvmState}
    (hsp : 352 ≤ s.stackSp.toNat) (hS : s.stackSp.toNat ≤ sd.toNat) (hS' : sd.toNat + 640 ≤ 2 ^ 64)
    (hF : s.stackSp.toNat ≤ fd.toNat) (hF' : fd.toNat + 512 ≤ 2 ^ 64)
    (hcap : (s.readU64 (sd + (SetOff.params + ParOff.confCapBps))).toNat ≤ 10000)
    (hband : (s.readU64 (sd + (SetOff.params + ParOff.bandBps))).toNat ≤ 10000)
    (h : aggregateFeed sd fd nowSlot nowTs s = .ok r t) :
    Frame s t (fun x => WSpan (s.stackSp - 352) 352 x ∨ WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨
      WSpan (fd + FeedOff.lastAggSlot) 16 x) ∧
    ((r = 1 ∧ aggregate (paramsView s sd) { slot := nowSlot.toNat, ts := nowTs.toNat } (keysView s sd) (postsView s fd hon)
          (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat =
        some ((t.readU64 (fd + Percolator.OracleAdapter.FeedOff.price)).toNat,
          (t.readU64 (fd + Percolator.OracleAdapter.FeedOff.conf)).toNat,
          (t.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat)) ∨
     (r = 0 ∧ aggregate (paramsView s sd) { slot := nowSlot.toNat, ts := nowTs.toNat } (keysView s sd) (postsView s fd hon)
          (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat = none ∧
        Frame s t (WSpan (s.stackSp - 352) 352) ∧
        t.readU64 (fd + Percolator.OracleAdapter.FeedOff.price) = s.readU64 (fd + Percolator.OracleAdapter.FeedOff.price) ∧
        t.readU64 (fd + Percolator.OracleAdapter.FeedOff.conf) = s.readU64 (fd + Percolator.OracleAdapter.FeedOff.conf) ∧
        t.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot) =
          s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)))
```

- Both branches are proved:
  - returns 1, and the three FEED words equal `aggregate` of the views (`= some (m, c, ps)`);
  - returns 0, the three words are unchanged, and `aggregate … = none`.
- Also proved: the frame (scratch 352 B, FEED words 24 B, lastAggSlot/aggCount 16 B).
- Witness (:5308): every hypothesis holds jointly for `zst`, set at 0x400000000, feed at 0x400001000.
  `aggregateFeed_total` (:5233) shows that `aggregateFeed` succeeds whenever `k ≤ 8`.
- ASSUMED:
  - `hsp`, `hS`, `hF`, `hS'`, `hF'`: the stack scratch lies below the set and feed data and nothing wraps. This is the sBPF
    memory map (stack 0x200000000.., input 0x400000000..), not a program check.
  - `hcap`, `hband ≤ 10^4`: canon, as in L1.
  - `k ≤ 8` is not a hypothesis: the program checks it (PushFeed.lean:454).
- Coverage: `prevSlot` is the feed's stored publishSlot. Model honesty is a free ghost `hon`.

## H1 (PF9) `post_requires_key` — PROVEN

`post_requires_key` — Companions/PushFeedVerify.lean:378 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem post_requires_key {input : Ptr} {s t : SvmState} (h : handlePost input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (set : AccountView) (sc : SvmState),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok set s ∧
      checkSet set r.2.2.2 s = .ok (AccountView.dataPtr set) s ∧
      (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64 < KEYS_MAX ∧
      s.readU8 (r.2.1 + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr r.2.1) =
        readPubkey s (keyEnt (AccountView.dataPtr set) (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64 + KeyOff.key) ∧
      s.readU8 (keyEnt (AccountView.dataPtr set) (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64 + KeyOff.live) = 1 ∧
      Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      sc.readU64 (keyEnt (AccountView.dataPtr set) (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64 + KeyOff.activeFrom)
        ≤ s.slot ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x)
```
`post_requires_key_active` — Companions/PushFeedVerify.lean:404 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem post_requires_key_active {s sc : SvmState} {a : UInt64}
    (hmem : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x) (hle : sc.readU64 a ≤ s.slot)
    (ha : s.stackSp.toNat ≤ a.toNat) (hnw : a.toNat + 8 ≤ 2 ^ 64) : s.readU64 a ≤ s.slot
```

- Witness: the Post `#eval` (TESTED, :5464) returns `ok`.
- ASSUMED: none for `post_requires_key`. `post_requires_key_active` restates the activeFrom fact in `s` under `ha`/`hnw` (set data
  at or above the stack, no wrap: memory map).

## H2 (PF16) `pause_pauser_disarms` — PROVEN

`pause_pauser_disarms` — Companions/PushFeedVerify.lean:3802 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem pause_pauser_disarms {input : Ptr} {s t : SvmState} (h : handleSetPause input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (signer : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok signer s ∧
      checkRoot r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧
      (readPubkey s (AccountView.keyPtr signer) ≠ readPubkey s (AccountView.dataPtr r.2.1 + RootOff.admin) →
       readPubkey s (AccountView.keyPtr signer) ≠ readPubkey s (AccountView.dataPtr r.2.1 + RootOff.guardian) →
       s.readU8 (r.2.2.1.ptr + 1) = 1 ∧ s.readU8 (r.2.1 + ABI.accIsWritableOffset) ≠ 0 ∧
       ∃ armed : Ptr,
         ((readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.pauser0) ∧
             armed = AccountView.dataPtr r.2.1 + RootOff.armed0) ∨
          (¬ (readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.pauser0) ∧
               s.readU8 (AccountView.dataPtr r.2.1 + RootOff.armed0) = 1) ∧
             readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.pauser1) ∧
             armed = AccountView.dataPtr r.2.1 + RootOff.armed1)) ∧
         s.readU8 armed = 1 ∧
         ∃ s1 t' : SvmState, s1 = s.writeU8 armed 0 ∧ s1.readU8 armed = 0 ∧
           pauseChain r.1 signer r.2.2.2 1 s1 = .ok () t' ∧ t.mem = t'.mem ∧
           ((s.readU64 (signer + ABI.accDataLenOffset)).toNat ≤ 10485760 → t.readU8 armed = 0))
```

- Witness: the SetPause `#eval` (:5465): pauser 0, not admin or guardian, `on = 1`, gives `armed0 1->0`.
- ASSUMED: for `t.readU8 armed = 0` (the disarm surviving the feed loop), the signer's data length is ≤ 10 MiB
  (MAX_PERMITTED_DATA_LENGTH, enforced by the Solana runtime, not by this program). Without it, the disarm is proved in `s1` and
  `t.mem = t'.mem`.

## H3 (PF11) `pause_zeroes_record` (+ parser refusal) — PROVEN

`pause_zeroes_record` — Companions/PushFeedVerify.lean:3704 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem pause_zeroes_record {input : Ptr} {s t : SvmState} (h : handleSetPause input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (signer : AccountView) (s1 : SvmState) (c0 : Ptr),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok signer s ∧
      checkRoot r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧ 3 ≤ r.1.toNat ∧ r.1.toNat ≤ 30 ∧
      Frame s s1 (WSpan (AccountView.dataPtr r.2.1 + RootOff.armed0) 2) ∧
      AccountView.nextCursor signer s1 = .ok c0 s1 ∧
      Frame s1 t (PW c0 (r.1.toNat - 2)) ∧
      ∀ j, j < r.1.toNat - 2 →
        AccountView.nextCursor (FA c0 j) s1 = .ok (FA c0 (j + 1)) s1 ∧
        s1.readU64 (FA c0 j + ABI.accDataLenOffset) = FeedOff.size ∧
        s1.readU32 (AccountView.dataPtr (FA c0 j) + FeedOff.magic2) = MAGIC_PFDA ∧
        t.readU8 (AccountView.dataPtr (FA c0 j) + FeedOff.paused) = s.readU8 (r.2.2.1.ptr + 1) ∧
        (s.readU8 (r.2.2.1.ptr + 1) = 1 →
          t.readU64 (AccountView.dataPtr (FA c0 j) + Percolator.OracleAdapter.FeedOff.price) = 0 ∧
          t.readU64 (AccountView.dataPtr (FA c0 j) + Percolator.OracleAdapter.FeedOff.publishSlot) = 0)
```
`paused_record_refused` — Companions/PushFeedVerify.lean:3842 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem paused_record_refused {feed : AccountView} {kp op fp : Ptr} {pinFid allowStale : Bool}
    {maxAge curSlot curTs : UInt64} {r : UInt64 × UInt64} {s t : SvmState}
    (hprice : s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.price) = 0)
    (h : Percolator.OracleAdapter.parseOracleFeed feed kp op fp Percolator.OracleAdapter.FEED_CUSTOM pinFid allowStale
      maxAge curSlot curTs s = .ok r t) :
    allowStale = true ∧ r = (0, 0) ∧
    ¬ (s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.publishSlot) ≤ curSlot ∧
        curSlot - s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.publishSlot) ≤ maxAge)
```
`paused_record_refused_zero` — Companions/PushFeedVerify.lean:3883 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem paused_record_refused_zero {feed : AccountView} {kp op fp : Ptr} {pinFid allowStale : Bool}
    {maxAge curSlot curTs : UInt64} {r : UInt64 × UInt64} {s t : SvmState}
    (hprice : s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.price) = 0)
    (hpub : s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.publishSlot) = 0)
    (h : Percolator.OracleAdapter.parseOracleFeed feed kp op fp Percolator.OracleAdapter.FEED_CUSTOM pinFid allowStale
      maxAge curSlot curTs s = .ok r t) :
    allowStale = true ∧ r = (0, 0) ∧ maxAge < curSlot
```
`paused_record_refused_nonvacuous` — Companions/PushFeedVerify.lean:4919 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem paused_record_refused_nonvacuous :
    pausedFeedState.readU64 (AccountView.dataPtr 0 + Percolator.OracleAdapter.FeedOff.price) = 0 ∧
    Percolator.OracleAdapter.parseOracleFeed 0 (AccountView.keyPtr 0) (AccountView.ownerPtr 0) 0
      Percolator.OracleAdapter.FEED_CUSTOM false true 10 100 0 pausedFeedState = .ok (0, 0) pausedFeedState
```
`paused_record_refused_strict` — Companions/PushFeedVerify.lean:4928 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem paused_record_refused_strict :
    ∀ r t, Percolator.OracleAdapter.parseOracleFeed 0 (AccountView.keyPtr 0) (AccountView.ownerPtr 0) 0
      Percolator.OracleAdapter.FEED_CUSTOM false false 10 100 0 pausedFeedState ≠ .ok r t
```

- Witnesses:
  - SetPause `#eval` (:5465): `paused=1 price 100->0 publishSlot 12->0`.
  - `paused_record_refused_nonvacuous` / `_strict` (:4919, :4928) are kernel-checked concrete states for the parser
    theorems.
- Parser facts are checked against `Percolator.OracleAdapter` as built in percolator-lean-a653dcf (pflean's LEAN_PATH):
  - `parseOracleFeed` is at OracleAdapter.lean:407 and the `price > 0` check at :425.
  - Its Custom branch is textually identical to this worktree's Percolator/OracleAdapter.lean:370-390.
- Nuance vs the brief: "price > 0 fails" is the result only when `allowStale = false`, or when the record is fresh. With
  `allowStale = true` and a stale record, the parser returns `ok (0, 0)` before the price check. See Observations.
- ASSUMED: none, besides the premise `hprice` (the H3 conclusion).

## H4 (PF10) delayed changes — PROVEN (in the brief's "state as" form)

`propose_sets_effective` — Companions/PushFeedVerify.lean:579 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem propose_sets_effective {input : Ptr} {s t : SvmState} (h : handlePropose input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (sc : SvmState) (root : AccountView) (s4 : SvmState),
      parseIxOnly input s = .ok r s ∧ Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x) ∧
      checkRoot root r.2.2.2 sc = .ok (AccountView.dataPtr root) sc ∧
      (((s.readU8 (r.2.2.1.ptr + 1) = Kind.addKey ∨ s.readU8 (r.2.2.1.ptr + 1) = Kind.setParams) ∧
          AccountView.nextCursor r.2.1 sc = .ok root sc ∧
          checkSet r.2.1 r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
          Frame sc s4 (WSpan (AccountView.dataPtr r.2.1 + SetOff.pKind) 72) ∧
          t.readU64 (AccountView.dataPtr r.2.1 + SetOff.pPropose) = s.slot ∧
          t.readU64 (AccountView.dataPtr r.2.1 + SetOff.pEffective) =
            s.slot + s4.readU64 (AccountView.dataPtr root + RootOff.addDelaySlots) ∧
          t.readU8 (AccountView.dataPtr r.2.1 + SetOff.pKind) = s.readU8 (r.2.2.1.ptr + 1)) ∨
       ((s.readU8 (r.2.2.1.ptr + 1) = Kind.setPolicy ∨ s.readU8 (r.2.2.1.ptr + 1) = Kind.closeFeed) ∧
          ∃ set : AccountView, AccountView.nextCursor r.2.1 sc = .ok set sc ∧ AccountView.nextCursor set sc = .ok root sc ∧
          checkFeed r.2.1 set r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
          Frame sc s4 (WSpan (AccountView.dataPtr r.2.1 + FeedOff.pKind) 56) ∧
          t.readU64 (AccountView.dataPtr r.2.1 + FeedOff.pPropose) = s.slot ∧
          t.readU64 (AccountView.dataPtr r.2.1 + FeedOff.pEffective) =
            s.slot + s4.readU64 (AccountView.dataPtr root + RootOff.addDelaySlots) ∧
          t.readU8 (AccountView.dataPtr r.2.1 + FeedOff.pKind) = s.readU8 (r.2.2.1.ptr + 1)))
```
`apply_needs_delay` — Companions/PushFeedVerify.lean:438 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem apply_needs_delay {input : Ptr} {s t : SvmState} (h : handleApply input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (sc : SvmState) (root : AccountView) (pend : Ptr),
      parseIxOnly input s = .ok r s ∧ Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x) ∧
      checkRoot root r.2.2.2 sc = .ok (AccountView.dataPtr root) sc ∧
      ((s.readU8 (r.2.2.1.ptr + 1) = 0 ∧ AccountView.nextCursor r.2.1 sc = .ok root sc ∧
          checkSet r.2.1 r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
          pend = AccountView.dataPtr r.2.1 + SetOff.pEffective ∧ sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pKind) ≠ 0) ∨
       (s.readU8 (r.2.2.1.ptr + 1) ≠ 0 ∧ ∃ set : AccountView, AccountView.nextCursor r.2.1 sc = .ok set sc ∧
          AccountView.nextCursor set sc = .ok root sc ∧
          checkFeed r.2.1 set r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
          pend = AccountView.dataPtr r.2.1 + FeedOff.pEffective ∧ sc.readU8 (AccountView.dataPtr r.2.1 + FeedOff.pKind) ≠ 0)) ∧
      sc.readU64 pend ≤ s.slot ∧
      s.slot - sc.readU64 pend < sc.readU64 (AccountView.dataPtr root + RootOff.addDelaySlots) * TTL_MULT
```

- Witnesses: Propose `#eval` (:5466, `pEffective = 1000 + 216000`) and Apply `#eval`s (:5467-5468).
- ASSUMED: none.
- Coverage / UNRESOLVED: the cross-handler invariant "pKind ≠ 0 → pEffective = pPropose + addDelaySlots" is not proved over all
  handlers. Proved instead: Propose writes it (H4a) and Apply requires the window (H4b). In v1.1, Apply, Cancel and Tighten clear
  the whole pending block (`zeroWords`, seen in apply_set_keys / tighten_keys). No theorem proves that no handler changes the
  root's addDelaySlots between Propose and Apply.

## H5 (PF14 / PF15) key invariants — PROVEN per handler

Definitions (PushFeedVerify.lean:3990-4000): `KeysDistinct s sd` (live keys pairwise distinct), `QuorumOk s sd` (`nLive < 2k ∧ k ≤ nLive`), `KR sd` (key region `[200, 584)`).

`initSet_keys` — Companions/PushFeedVerify.lean:4787 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem initSet_keys {input : Ptr} {s t : SvmState} (h : handleInitSet input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (root admin : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok root s ∧
      AccountView.nextCursor root s = .ok admin s ∧
      checkRoot root r.2.2.2 s = .ok (AccountView.dataPtr root) s ∧ requireAdmin (AccountView.dataPtr root) admin s = .ok () s ∧
      readPubkey s (AccountView.ownerPtr r.2.1) = readPubkey s r.2.2.2 ∧
      s.readU64 (r.2.1 + ABI.accDataLenOffset) = SetOff.size ∧ s.readU32 (AccountView.dataPtr r.2.1 + SetOff.magic) = 0 ∧
      3 ≤ (s.readU8 (r.2.2.1.ptr + 1)).toNat ∧ (s.readU8 (r.2.2.1.ptr + 1)).toNat ≤ 8 ∧
      requireCanon (r.2.2.1.ptr + 8) s = .ok () s ∧
      keysOk (s.readU64 (r.2.2.1.ptr + 8 + ParOff.k)) (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 = true ∧
      (s.readU64 (r.2.2.1.ptr + 8 + ParOff.k)).toNat + 1 ≤ (s.readU8 (r.2.2.1.ptr + 1)).toNat ∧
      (t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat = (s.readU8 (r.2.2.1.ptr + 1)).toNat ∧
      ((∀ c : UInt64, c.toNat < 8 → ¬ WSpan (AccountView.dataPtr r.2.1) 640 (r.2.2.1.ptr + 8 + ParOff.k + c) ∧
          s.stackSp.toNat ≤ (r.2.2.1.ptr + 8 + ParOff.k + c).toNat) →
        t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = s.readU64 (r.2.2.1.ptr + 8 + ParOff.k) ∧
        QuorumOk t (AccountView.dataPtr r.2.1))
```

`initSet_distinct` — Companions/PushFeedVerify.lean:5037 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem initSet_distinct {input : Ptr} {s t : SvmState} (h : handleInitSet input s = .ok () t) :
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
      ((AccountView.dataPtr r.2.1).toNat + 640 < 2 ^ 64 →
       (∀ x, KR (AccountView.dataPtr r.2.1) x → s.stackSp.toNat ≤ x.toNat) →
       (∀ k : UInt64, k.toNat < (s.readU8 (r.2.2.1.ptr + 1)).toNat → ∀ x,
          WSpan (r.2.2.1.ptr + 8 + ParOff.size + k * 32) 32 x → ¬ KR (AccountView.dataPtr r.2.1) x) →
       KeysDistinct t (AccountView.dataPtr r.2.1))
```

`apply_set_keys` — Companions/PushFeedVerify.lean:4271 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem apply_set_keys {input : Ptr} {s t : SvmState} (h : handleApply input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (sc : SvmState),
      parseIxOnly input s = .ok r s ∧ Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x) ∧
      (s.readU8 (r.2.2.1.ptr + 1) = 0 →
        checkSet r.2.1 r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
        ((sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pKind) = Kind.addKey ∧
          (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 < KEYS_MAX ∧
          sc.readU8 (keyEnt (AccountView.dataPtr r.2.1) (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 +
            KeyOff.live) = 0 ∧
          (∀ j : UInt64, j < KEYS_MAX → sc.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) = 1 →
            readPubkey sc (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key) ≠
              readPubkey sc (AccountView.dataPtr r.2.1 + SetOff.pPayload)) ∧
          keysOk (sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.params))
            ((sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 + 1) = true ∧
          t.readU8 (keyEnt (AccountView.dataPtr r.2.1) (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 +
            KeyOff.live) = 1 ∧
          readPubkey t (keyEnt (AccountView.dataPtr r.2.1) (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 +
            KeyOff.key) = readPubkey sc (AccountView.dataPtr r.2.1 + SetOff.pPayload) ∧
          (∀ j : UInt64, j < KEYS_MAX → j ≠ (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 →
            t.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) =
              sc.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) ∧
            readPubkey t (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key) =
              readPubkey sc (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key)) ∧
          t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) ∧
          t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive) =
            ((sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 + 1).toUInt8 ∧
          ((sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.params)).toNat ≤ 8 → QuorumOk t (AccountView.dataPtr r.2.1)) ∧
          (KeysDistinct sc (AccountView.dataPtr r.2.1) → KeysDistinct t (AccountView.dataPtr r.2.1))) ∨
         (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pKind) ≠ Kind.addKey ∧
          requireCanon (AccountView.dataPtr r.2.1 + SetOff.pPayload) sc = .ok () sc ∧
          keysOk (sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.pPayload + ParOff.k))
            (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 = true ∧
          (sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.pPayload + ParOff.k)).toNat + 1 ≤
            (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat ∧
          t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) =
            sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.pPayload + ParOff.k) ∧
          QuorumOk t (AccountView.dataPtr r.2.1) ∧
          (t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params)).toNat + 1 ≤
            (t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat ∧
          (KeysDistinct sc (AccountView.dataPtr r.2.1) → KeysDistinct t (AccountView.dataPtr r.2.1)))))
```

`tighten_keys` — Companions/PushFeedVerify.lean:4512 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem tighten_keys {input : Ptr} {s t : SvmState} (h : handleTighten input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (root admin : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok root s ∧
      AccountView.nextCursor root s = .ok admin s ∧
      checkRoot root r.2.2.2 s = .ok (AccountView.dataPtr root) s ∧ requireAdmin (AccountView.dataPtr root) admin s = .ok () s ∧
      checkSet r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧
      requireCanon (r.2.2.1.ptr + 8) s = .ok () s ∧
      s.readU64 (AccountView.dataPtr r.2.1 + SetOff.params + ParOff.k) ≤ s.readU64 (r.2.2.1.ptr + 8 + ParOff.k) ∧
      3 ≤ (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat ∧
      (s.readU64 (r.2.2.1.ptr + 8 + ParOff.k)).toNat + 1 ≤ (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat ∧
      t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive) = s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive) ∧
      (KeysDistinct s (AccountView.dataPtr r.2.1) ↔ KeysDistinct t (AccountView.dataPtr r.2.1)) ∧
      ((∀ c : UInt64, c.toNat < 8 →
          ¬ WSpan (AccountView.dataPtr r.2.1 + SetOff.prev) 48 (r.2.2.1.ptr + 8 + ParOff.k + c)) →
        t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = s.readU64 (r.2.2.1.ptr + 8 + ParOff.k) ∧
        ((s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat <
            2 * (s.readU64 (AccountView.dataPtr r.2.1 + SetOff.params + ParOff.k)).toNat →
          QuorumOk t (AccountView.dataPtr r.2.1)))
```

`revertTighten_keys` — Companions/PushFeedVerify.lean:4119 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem revertTighten_keys {input : Ptr} {s t : SvmState} (h : handleRevertTighten input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (root gu : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok root s ∧ AccountView.nextCursor root s = .ok gu s ∧
      checkRoot root r.2.2.2 s = .ok (AccountView.dataPtr root) s ∧ requireGuardian (AccountView.dataPtr root) gu s = .ok () s ∧
      checkSet r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧
      requireCanon (AccountView.dataPtr r.2.1 + SetOff.prev) s = .ok () s ∧
      keysOk (s.readU64 (AccountView.dataPtr r.2.1 + SetOff.prev + ParOff.k))
        (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 = true ∧
      t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = s.readU64 (AccountView.dataPtr r.2.1 + SetOff.prev + ParOff.k) ∧
      Frame s t (WSpan (AccountView.dataPtr r.2.1 + SetOff.params) 48) ∧
      QuorumOk t (AccountView.dataPtr r.2.1) ∧
      (KeysDistinct s (AccountView.dataPtr r.2.1) ↔ KeysDistinct t (AccountView.dataPtr r.2.1))
```

`removeKey_keys` — Companions/PushFeedVerify.lean:4605 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem removeKey_keys {input : Ptr} {s t : SvmState} (h : handleRemoveKey input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (root signer : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok root s ∧
      AccountView.nextCursor root s = .ok signer s ∧
      checkRoot root r.2.2.2 s = .ok (AccountView.dataPtr root) s ∧
      requireAdminOrGuardian (AccountView.dataPtr root) signer s = .ok () s ∧
      checkSet r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧
      (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 < KEYS_MAX ∧
      s.readU8 (keyEnt (AccountView.dataPtr r.2.1) (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 + KeyOff.live) = 1 ∧
      t.readU8 (keyEnt (AccountView.dataPtr r.2.1) (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 + KeyOff.live) = 0 ∧
      (∀ j : UInt64, j < KEYS_MAX → j ≠ (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 →
        t.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) =
          s.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) ∧
        readPubkey t (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key) =
          readPubkey s (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key)) ∧
      t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = s.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) ∧
      t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive) =
        ((s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 - 1).toUInt8 ∧
      (KeysDistinct s (AccountView.dataPtr r.2.1) → KeysDistinct t (AccountView.dataPtr r.2.1)) ∧
      (1 ≤ (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat →
        (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat <
          2 * (s.readU64 (AccountView.dataPtr r.2.1 + SetOff.params)).toNat →
        (t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat <
          2 * (t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params)).toNat)
```

`liveKeyDupLoop_ok` — Companions/PushFeedVerify.lean:3917 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem liveKeyDupLoop_ok {sd kp : Ptr} {skip i : UInt64} {u : Unit} {s t : SvmState}
    (h : liveKeyDupLoop sd kp skip i s = .ok u t) :
    ∀ j : UInt64, i ≤ j → j < KEYS_MAX → j ≠ skip → s.readU8 (keyEnt sd j + KeyOff.live) = 1 →
      readPubkey s (keyEnt sd j + KeyOff.key) ≠ readPubkey s kp
```

`liveKeyDupLoop_of` — Companions/PushFeedVerify.lean:3960 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem liveKeyDupLoop_of {sd kp : Ptr} {skip i : UInt64} {s : SvmState}
    (hall : ∀ j : UInt64, i ≤ j → j < KEYS_MAX → j ≠ skip → s.readU8 (keyEnt sd j + KeyOff.live) = 1 →
      readPubkey s (keyEnt sd j + KeyOff.key) ≠ readPubkey s kp) :
    liveKeyDupLoop sd kp skip i s = .ok () s
```

- Per handler:

  | Handler | PF14 (distinct live keys) | PF15 |
  |---|---|---|
  | InitSet | established (`initSet_distinct`) | `QuorumOk t` (`initSet_keys`) |
  | Apply AddKey | preserved | `QuorumOk t` given canon `k ≤ 8` |
  | Apply SetParams | preserved | `QuorumOk t` and `k + 1 ≤ nLive` (v1.1) |
  | Tighten | iff | `QuorumOk t` given the prior `2·k_old > nLive` (inductive form) |
  | RevertTighten | iff | `QuorumOk t` outright |
  | RemoveKey | preserved | `2k > nLive` preserved; `k ≤ nLive` not kept, as the brief exempts it |

- Witnesses: `#eval` runs of InitSet, Apply AddKey / SetParams, Tighten, RevertTighten and RemoveKey (:5467-5472) all return
  `ok`. Also `example`s :4934-4935.
- ASSUMED (input layout; the program does not check these; true in the Agave input layout, where ix data follows all
  accounts):
  - tighten_keys: the instruction's `k` word does not overlap the set's `prev` block.
  - initSet_keys: the instruction's `k` word is outside the set's 640 B and at or above `stackSp`.
  - initSet_distinct: the set's data does not wrap, its key region is at or above `stackSp`, and the instruction's key list
    does not overlap the key region.
  - apply_set_keys (AddKey) needs `k ≤ 8` for `QuorumOk`. Canon enforces it where `k` is written (requireCanon, lines as in L1),
    but no all-handler invariant proof is given.
  - removeKey_keys needs `nLive ≥ 1` for `2k > nLive`. That holds if `nLive` counts the live entries; this invariant is not
    proved.
- Coverage / UNRESOLVED:
  - "nLive = number of live entries" is not proved.
  - The k ≤ 8 canon is not proved as a global invariant.
  - Propose AddKey's gate (index not live, key not live, non-zero) is checked again at Apply. `apply_set_keys` covers the Apply
    side.

## H6 (PF5) `post_frame` — PROVEN (full handler, not only the fallback)

`post_frame` — Companions/PushFeedVerify.lean:2842 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem post_frame {input : Ptr} {s t : SvmState} (hsp : 40 + 352 * 28 ≤ s.stackSp.toNat)
    (h : handlePost input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (set : AccountView) (sc : SvmState) (c0 : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok set s ∧
      1 ≤ (s.readU8 (r.2.2.1.ptr + PostIx.count)).toNat ∧ (s.readU8 (r.2.2.1.ptr + PostIx.count)).toNat ≤ 28 ∧
      Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      AccountView.nextCursor set sc = .ok c0 sc ∧
      (s.stackSp.toNat ≤ c0.toNat → c0.toNat + 10848 * 30 ≤ 2 ^ 64 →
        Frame s t (PostW s.stackSp c0 (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64
          (s.readU8 (r.2.2.1.ptr + PostIx.count)).toNat))
```
`postChain_ok` — Companions/PushFeedVerify.lean:2273 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem postChain_ok {n : UInt64} {sd : Ptr} {set : AccountView} {progId ixp : Ptr} {ki nowSlot nowTs keyGen b r : UInt64}
    {sp : UInt64} {s1 t : SvmState} (hbLo : 1 ≤ b.toNat) (hbHi : b.toNat ≤ 28)
    (hsp : 352 * 28 ≤ s1.stackSp.toNat) (hsp' : s1.stackSp.toNat ≤ sp.toNat)
    (h : postChain n sd set progId ixp ki nowSlot nowTs keyGen b s1 = .ok r t) :
    ∃ c0, AccountView.nextCursor set s1 = .ok c0 s1 ∧
      (sp.toNat ≤ c0.toNat → c0.toNat + 10848 * 30 ≤ 2 ^ 64 → Frame s1 t (PostW sp c0 ki b.toNat))
```
`postOne_frame` — Companions/PushFeedVerify.lean:1984 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem postOne_frame {sd : Ptr} {set feed : AccountView} {progId ent : Ptr} {ki nowSlot nowTs keyGen w : UInt64}
    {s t : SvmState} (h : postOne sd set feed progId ent ki nowSlot nowTs keyGen s = .ok w t) :
    s.readU8 feed = 0xFF ∧ s.readU8 (feed + ABI.accIsWritableOffset) ≠ 0 ∧
    checkFeed feed set progId s = .ok (AccountView.dataPtr feed) s ∧
    Frame s t (postFoot s.stackSp (AccountView.dataPtr feed) ki) ∧
    (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 352) ∧ (w = 0 ∨ w = 1)
```
`aggregateFeed_frame` — Companions/PushFeedVerify.lean:1878 — axioms `[propext, Classical.choice, Quot.sound]`

```lean
theorem aggregateFeed_frame (sd fd nowSlot nowTs : UInt64) {r : UInt64} {s t : SvmState}
    (h : aggregateFeed sd fd nowSlot nowTs s = .ok r t) :
    Frame s t (fun x => WSpan (s.stackSp - 352) 352 x ∨ WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨
      WSpan (fd + FeedOff.lastAggSlot) 16 x) ∧ t.stackSp = s.stackSp - 352 ∧ (r = 0 ∨ r = 1)
```

- `PostW sp c0 ki b x` (PushFeedVerify.lean:2156; `feedFoot` :2150; `FA c0 j = c0 + 10848·j` :2062) is: `x < sp` (stack: aggregation scratch and
  clock buffer) or, for some `j < b`, one of the following in feed `FA c0 j = c0 + 10848·j`:
  - post slot `ki` (36 B);
  - price/conf/publishSlot (24 B);
  - lastAggSlot/aggCount (16 B).
- No other feed byte, the set, the pusher or any other input byte changes.
- The FEED words and lastAggSlot/aggCount are written only by `aggregateFeed` (`aggregateFeed_frame`). `postOne`'s own stores
  stay inside the post slot (`frame_post_stores`, inside `postOne_frame`).
- Witness: the Post `#eval` (:5464): ok, `stackSp = 0x300000000`, feed cursor `0x400005148`, so both layout hypotheses hold.
- ASSUMED:
  - `hsp : 40 + 352·28 ≤ stackSp`: the sBPF stack has room for the clock buffer and 28 scratch frames. This is the runtime
    memory map (STACK_MEM_HI = 0x300000000 in lean-svm's serializeTx).
  - The implication's premises: the feed accounts lie at or above `stackSp` and the 30 strides of 10848 B from `c0` do not
    wrap. This is the input region layout (0x400000000..).
- The stride 10848 is proved from each feed's `checkFeed` (512 B) and non-dup marker. It is not assumed.

---

## Observations (not counterexamples to the obligations)

1. **RemoveKey can leave `k > nLive`** (proved, stated in `removeKey_keys`'s docstring, example :4935):
   - Alice and Bob are the only two live pushers of a set with `k = 2`. The guardian removes Bob, so `nLive = 1 < k = 2`.
   - The feed then goes stale: no quorum is possible until a key is added (Propose/Apply AddKey) or params change.
   - This is by design (PushFeed.lean:1084-1086, "stale beats wrong"). The brief exempts RemoveKey from `k ≤ nLive`.
2. **Toly's parser on a paused record** (`paused_record_refused`):
   - A consumer that calls `parseOracleFeed` with `allowStale = true` on a paused PushFeed record (price 0, publishSlot 0) gets
     `ok (0, 0)`, not an error, once `curSlot > maxAge` (OracleAdapter.lean:421-424 in a653dcf).
   - With `allowStale = false` it is always refused.
   - So a pause is safe exactly when consumers treat `(0, 0)` as "no price". That is a property of Toly's consumer code and
     is not checked here.

## Coverage gaps (UNRESOLVED)

- **Handler witnesses:** the non-vacuity witnesses for H1–H6 are `#eval` runs (TESTED), not kernel-checked. A kernel-checked
  successful handler run would need the well-founded loops to reduce, which `decide`/`rfl` do not do.
- **Cross-handler invariants not proved:**
  - "nLive = live count";
  - global `k ≤ 8`;
  - "pending block written only by Propose";
  - "addDelaySlots fixed after InitRoot".
- **Handlers without obligations, not covered:** InitRoot, InitFeed, Cancel, SetPausers. The v1.1 change "pauser0 ≠ pauser1" is
  not covered by a theorem.
- **Scope:** all results are about the Lean program (`Companions.PushFeed`). The link to the certified ELF is the lead's
  certifier, which I did not rerun.

## Lead's check

Ran 22 Dec 2026 on this branch, exit 0 (`lake build` "Build completed successfully (499 jobs)"; pflean exit 0; REPORT present;
no `sorry` in Companions/PushFeedVerify*.lean, which is now only PushFeedVerify.lean):
`cd companions && PATH=$HOME/.elan/bin:$PATH lake build Companions.PushFeed Companions.PushFeedModel && lake env lean Companions/PushFeedVerify.lean && test -f proofs/pushfeed/REPORT.md && ! grep -n "sorry" Companions/PushFeedVerify*.lean`
