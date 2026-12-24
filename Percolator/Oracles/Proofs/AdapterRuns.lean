import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.CallAccepted
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.HandlerContract
import LeanSVM.Verify.WitnessAuto
import Percolator.Oracle.Impl.AdapterCrank
import Percolator.Oracles.Audit.AdapterCrankProgram
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Proofs.AdapterReadU128
import Percolator.Oracles.Proofs.AdapterRecordWorks

/-!
# An Init, a Record for every feed format and a Crank of the adapter succeed

One chain per feed format, at slot 100: an adapter for one market of a stand-in Core, and a feed. An Init succeeds on a
fresh adapter, a Record on a set up one, and a Crank calls Core on one that already holds a publication. The adapter's
bytes are written out here, not taken from the run before. The Core that the Crank calls is a stand-in that
accepts and checks no signature, so `Runs` says itself that account 2 is the address the adapter signs with.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRuns

open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Oracle Percolator.OracleAdapter

abbrev pid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev adapter : Pubkey := ⟨10, 11, 12, 13⟩
abbrev core : Pubkey := ⟨20, 21, 22, 23⟩
abbrev market : Pubkey := ⟨30, 31, 32, 33⟩
abbrev feed : Pubkey := ⟨40, 41, 42, 43⟩
abbrev quoteFeed : Pubkey := ⟨44, 45, 46, 47⟩
abbrev source : Pubkey := ⟨50, 51, 52, 53⟩
abbrev dex : Pubkey := ⟨70, 71, 72, 73⟩
/-- `["orac", adapter]` of this program. -/
def authority : Pubkey := byteArrayReadPubkey ⟨⟨[6, 161, 79, 251, 31, 51, 39, 188, 220, 4, 227, 249, 153, 48, 173,
  54, 25, 16, 111, 42, 238, 195, 180, 57, 242, 120, 1, 93, 130, 244, 250, 203]⟩⟩ 0
def bump : UInt8 := 254

/-- `size` zero bytes with these fields written over them. -/
def bytes (size : Nat) (fields : List (Nat × List UInt8)) : ByteArray :=
  ⟨⟨(List.range size).map fun i =>
    (fields.findSome? fun f => if f.1 ≤ i then f.2[i - f.1]? else none).getD 0⟩⟩

def u64 (v : UInt64) : List UInt8 := u64ToLeBytes v
def key (k : Pubkey) : List UInt8 := pubkeyToBytes k

def marketAccount : ChainAcct :=
  ⟨market, core, 1_000_000, bytes 424 [(0, u32ToLeBytes MAGIC_MARKET), (8, u64 7), (16, key dex), (48, key authority),
    (Percolator.Rec.Market.maxStalenessOff.toNat, u64 1000), (Percolator.Rec.Market.maxMoveBpsOff.toNat, u64 100)],
    false⟩

def customData : ByteArray :=
  bytes 32 [(0, u32ToLeBytes MAGIC_FEED), (8, u64 100_000_000), (24, u64 100)]

def pythId : Pubkey := ⟨60, 61, 62, 63⟩

/-- 100 at the publish time `time`, fully verified, posted in slot 100. -/
def pythData : ByteArray :=
  bytes 133 [(0, u64 DISC_PYTH_V2), (40, [1]), (41, key pythId), (73, u64 100_000_000),
    (89, u32ToLeBytes 0xFFFFFFFA), (93, u64 1000), (125, u64 100)]

def chainlinkData : ByteArray :=
  bytes 248 [(0, u64 DISC_CHAINLINK), (8, [2]), (138, [6]), (143, u32ToLeBytes 1), (148, u32ToLeBytes 1),
    (152, u32ToLeBytes 1), (200, u64 100), (216, u64 100_000_000)]

def switchboardData : ByteArray :=
  bytes 2392 [(0, u64 DISC_SWITCHBOARD), (2264, u64 100), (2272, u64 0x56BC75E2D6310), (2360, [1]),
    (2368, u64 100)]

def feedAccount (k : Pubkey) (data : ByteArray) : ChainAcct := ⟨k, source, 1_000_000, data, false⟩

/-- The setup words of an adapter for `feed` in `format`, and no publication yet. -/
def setup (format flags : UInt8) (extra : List (Nat × List UInt8)) : ByteArray :=
  bytes 472 ([(432, key dex), (464, u64 7), (0, u32ToLeBytes Percolator.Oracle.Rec.Adapter.marker), (4, [bump]), (5,
    [format]), (7, [flags]),
    (8, key core), (40, key market), (72, key feed), (104, u64 50), (112, u64 100), (128, key source),
    (160, key pythId)] ++ extra)

def adapterAccount (data : ByteArray) : ChainAcct := ⟨adapter, pid, 1_000_000, data, false⟩

def chain (accounts : List ChainAcct) : Chain := mkChain 100 accounts (unixTimestamp := 1000)

/-! ### Init -/

def initData (hasQuote : UInt8) : ByteArray :=
  ⟨⟨[0, hasQuote, FEED_CUSTOM, if hasQuote = 1 then FEED_CUSTOM else 0] ++ u64 50 ++ u64 100 ++ u64 0 ++
    List.replicate 64 0 ++ [0] ++ u64 0 ++ u64 0⟩⟩

def fresh : ByteArray := bytes 472 []

def initChain : Chain :=
  chain [adapterAccount fresh, ⟨authority, systemProgId, 0, ⟨⟨[]⟩⟩, false⟩, ⟨core, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩,
    marketAccount, feedAccount feed customData, feedAccount quoteFeed customData]

def initMetas (hasQuote : UInt8) : List TxAccMeta :=
  [⟨adapter, true⟩, ⟨authority, false⟩, ⟨core, false⟩, ⟨market, false⟩, ⟨feed, false⟩] ++
    if hasQuote = 1 then [⟨quoteFeed, false⟩] else []

def initCall (hasQuote : UInt8) (enough : 5 ≤ (initMetas hasQuote).length)
    (fits : AgaveTxBounds initChain (initMetas hasQuote) [adapter] (initData hasQuote))
    (opcode : 0 < (initData hasQuote).size ∧ byteArrayRead (initData hasQuote) 0 = 0) :
    Percolator.Oracles.Audit.AdapterInit.Init where
  c := initChain
  pid := pid
  sg := [adapter]
  ix := initData hasQuote
  metas := initMetas hasQuote
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := enough
  fits := fits
  opcode := opcode
  policy := defaultCpiHandler_satisfies_cpiPolicyNested pid
  unlinked := unlinked_nil

theorem init_succeeds (hasQuote : UInt8)
    (good : Contract.succeeded (Adapter.dispatch ACC_MEM_LO
      (serializeTx initChain (initMetas hasQuote) [adapter] (initData hasQuote) pid)) = true)
    (enough : 5 ≤ (initMetas hasQuote).length)
    (fits : AgaveTxBounds initChain (initMetas hasQuote) [adapter] (initData hasQuote))
    (opcode : 0 < (initData hasQuote).size ∧ byteArrayRead (initData hasQuote) 0 = 0) :
    (initCall hasQuote enough fits opcode).ok := by
  have start : (initCall hasQuote enough fits opcode).start =
      serializeTx initChain (initMetas hasQuote) [adapter] (initData hasQuote) pid :=
    serializeTxWithCpi_default ..
  cases run : Adapter.dispatch ACC_MEM_LO
      (serializeTx initChain (initMetas hasQuote) [adapter] (initData hasQuote) pid) with
  | ok _ post => exact ⟨post, by rw [start, run]⟩
  | err _ _ =>
    rw [run] at good
    exact Bool.noConfusion good

theorem initExample : Percolator.Oracles.Audit.AdapterInit.Example := by
  intro hasQuote small
  have two : hasQuote = 0 ∨ hasQuote = 1 := by
    have le : hasQuote.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp small
    by_cases zero : hasQuote.toNat = 0
    · exact .inl (UInt8.toNat_inj.mp zero)
    · exact .inr (UInt8.toNat_inj.mp (show hasQuote.toNat = 1 by omega))
  rcases two with rfl | rfl
  · exact ⟨initCall 0 (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel), rfl,
      init_succeeds 0 (by decide +kernel) _ _ _⟩
  · exact ⟨initCall 1 (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel), rfl,
      init_succeeds 1 (by decide +kernel) _ _ _⟩

/-! ### Record -/

def sideKey (quote : Bool) : Pubkey := if quote then quoteFeed else feed

/-- An adapter that reads both its feeds in `format`. -/
def recordData (format : UInt8) : ByteArray :=
  setup format FLAG_HAS_QUOTE [(6, [format]), (192, key quoteFeed), (224, key source)]

def recordChain (quote : Bool) (format : UInt8) (data : ByteArray) : Chain :=
  chain [adapterAccount (recordData format), feedAccount (sideKey quote) data]

def recordMetas (quote : Bool) : List TxAccMeta := [⟨adapter, true⟩, ⟨sideKey quote, false⟩]

def recordIx (quote : Bool) (format : UInt8) : ByteArray := ⟨⟨[2, format + (if quote then 4 else 0)]⟩⟩

def dep : Deployment := Deployment.anyone pid Adapter.dispatch (fun _ => True) (fun _ => False)

/-- What the adapter's bytes and the feed account say, for one format and one side. -/
structure Ready (quote : Bool) (format : UInt8) (data : ByteArray) : Prop where
  adapterHere : (recordChain quote format data).acctOrEmpty adapter = adapterAccount (recordData format)
  feedHere : (recordChain quote format data).acctOrEmpty (sideKey quote) = feedAccount (sideKey quote) data
  size : UInt64.ofNat (recordData format).size = Rec.Adapter.size
  magic : byteArrayReadU32 (recordData format) (0 : UInt64).toNat = MAGIC_ADAPTER
  flags : byteArrayRead (recordData format) Rec.Adapter.flagsOff.toNat &&& FLAG_HAS_QUOTE ≠ 0
  format_ : byteArrayRead (recordData format)
    (if quote then Rec.Adapter.quoteFeedTypeOff else Rec.Adapter.feedTypeOff).toNat = format
  key_ : byteArrayReadPubkey (recordData format)
    (if quote then Rec.Adapter.quoteFeedOff else Rec.Adapter.feedAccountOff).toNat = sideKey quote
  owner_ : byteArrayReadPubkey (recordData format)
    (if quote then Rec.Adapter.quoteFeedOwnerOff else Rec.Adapter.feedOwnerOff).toNat = source
  writable : metaIsWritable (recordMetas quote) adapter = true
  unique : ((recordMetas quote).map TxAccMeta.key).Nodup
  bounds : AgaveTxBounds (recordChain quote format data) (recordMetas quote) [] (recordIx quote format)
  first : byteArrayRead (recordIx quote format) 0 = 2
  second : byteArrayRead (recordIx quote format) 1 = format + (if quote then 4 else 0)
  long : 2 ≤ (recordIx quote format).size

theorem records {quote : Bool} {format : UInt8} {read : Limits → Query (Fin 2) 2 Reading} {data : ByteArray}
    (works : Percolator.Oracles.Audit.AdapterRecordProgram.Works quote format read) (ready : Ready quote format data)
    (readable : ∀ (lim : Limits) (x : Query.Inputs (Fin 2)), (x.acct 1).data = data →
      ∃ r, (read lim).eval x = .ok r) :
    ∃ (d : Deployment) (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
      d.entrypoint = Adapter.dispatch ∧ byteArrayRead ix 0 = 2 ∧
      byteArrayRead ix 1 = format + (if quote then 4 else 0) ∧ EntryStep d c (.ours ms sg ix []) c' := by
  have run := works dep rfl defaultCpiHandler [] (fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested pid) unlinked_nil (recordChain quote format data)
    (recordMetas quote) [] (recordIx quote format) (fun _ h => nomatch h) ready.bounds ready.first ready.second
    ready.long (Nat.le_refl 2) ready.unique (by
      intro x saw
      have keys : [adapter, sideKey quote] = [x.key 0, x.key 1] := saw.keys
      simp only [List.cons.injEq, and_true] at keys
      have own : x.acct 0 = adapterAccount (recordData format) := by
        rw [saw.acct, ← keys.1]
        exact ready.adapterHere
      have other : x.acct 1 = feedAccount (sideKey quote) data := by
        rw [saw.acct, ← keys.2]
        exact ready.feedHere
      obtain ⟨r, readOk⟩ := readable ⟨⟨(recordChain quote format data).slot,
        (recordChain quote format data).unixTimestamp⟩,
        Audit.AdapterRecordProgram.wordAt (x.acct 0).data Rec.Adapter.maxFeedAgeOff,
        Audit.AdapterRecordProgram.wordAt (x.acct 0).data Rec.Adapter.maxConfBpsOff⟩ x (congrArg ChainAcct.data other)
      refine ⟨by
        rw [own]
        exact (by decide : (1_000_000 : UInt64) ≠ 0), r, ?_⟩
      unfold Percolator.Oracles.Audit.AdapterRecordProgram.Allowed
      refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_, ?_, readOk⟩
      · rw [saw.writable, ← keys.1]
        exact ready.writable
      · rw [own, saw.program]
        rfl
      · rw [own]
        exact ready.size
      · rw [own]
        exact ready.magic
      · rw [own]
        exact ready.flags
      · rw [own]
        exact ready.format_
      · change x.key 1 = byteArrayReadPubkey (x.acct 0).data _
        rw [own, ← keys.2]
        exact ready.key_.symm
      · change (x.acct 1).owner = byteArrayReadPubkey (x.acct 0).data _
        rw [own, other]
        exact ready.owner_.symm)
  obtain ⟨c', step⟩ := run
  exact ⟨dep, _, c', _, _, _, rfl, ready.first, ready.second, step⟩

theorem recordExample : Percolator.Oracles.Audit.AdapterRecordProgram.Example := by
  intro quote format small
  have four : format = 0 ∨ format = 1 ∨ format = 2 ∨ format = 3 := by
    have le : format.toNat ≤ 3 := UInt8.le_iff_toNat_le.mp small
    rcases show format.toNat = 0 ∨ format.toNat = 1 ∨ format.toNat = 2 ∨ format.toNat = 3 by omega with
      h | h | h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (.inl (UInt8.toNat_inj.mp h))
    · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h)))
    · exact .inr (.inr (.inr (UInt8.toNat_inj.mp h)))
  have custom : ∀ (lim : Limits) (x : Query.Inputs (Fin 2)), (x.acct 1).data = customData →
      ∃ r, (judged (l := 2) false (seeCustom 1) lim).eval x = .ok r := fun lim x is => by
    obtain ⟨s, ok, -⟩ := AdapterRead.custom 2 2 1 lim.now x (is ▸ by decide +kernel)
    exact ⟨judge false lim s, by rw [(AdapterRead.reads 2 lim x).1, ok]
                                 rfl⟩
  have pyth : ∀ (b : Bool) (lim : Limits) (x : Query.Inputs (Fin 2)), (x.acct 1).data = pythData →
      ∃ r, (pythReading (l := 2) lim b).eval x = .ok r := fun b lim x is => by
    obtain ⟨s, ok, -⟩ := AdapterRead.pyth 2 2 1 lim.now
      ((byteArrayRead (x.acct 0).data 7 &&& (if b then FLAG_PIN_QFID else FLAG_PIN_FID)) != 0)
      (.field 0 (if b then Rec.Adapter.quoteFeedIdOff else Rec.Adapter.feedIdOff)) x (is ▸ by decide +kernel)
    exact ⟨judge true lim s, by rw [(AdapterRead.reads 2 lim x).2.2.2 b, ok]
                                rfl⟩
  have chainlink : ∀ (lim : Limits) (x : Query.Inputs (Fin 2)), (x.acct 1).data = chainlinkData →
      ∃ r, (judged (l := 2) false (seeChainlink 1) lim).eval x = .ok r := fun lim x is => by
    obtain ⟨s, ok, -⟩ := AdapterRead.chainlink 2 2 1 lim.now x (is ▸ by decide +kernel) (is ▸ by decide +kernel)
    exact ⟨judge false lim s, by rw [(AdapterRead.reads 2 lim x).2.1, ok]
                                 rfl⟩
  have switchboard : ∀ (lim : Limits) (x : Query.Inputs (Fin 2)), (x.acct 1).data = switchboardData →
      ∃ r, (judged (l := 2) false (seeSwitchboard 1) lim).eval x = .ok r := fun lim x is => by
    obtain ⟨s, ok, -⟩ := AdapterRead.switchboard 2 2 1 lim.now x (is ▸ by decide +kernel)
    exact ⟨judge false lim s, by rw [(AdapterRead.reads 2 lim x).2.2.1, ok]
                                 rfl⟩
  have ready : ∀ (q : Bool) (f : UInt8) (data : ByteArray),
      ((q = false ∨ q = true) ∧ (f = 0 ∧ data = customData ∨ f = 1 ∧ data = pythData ∨
        f = 2 ∧ data = chainlinkData ∨ f = 3 ∧ data = switchboardData)) → Ready q f data := by
    rintro q f data ⟨sides, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    all_goals
      rcases sides with rfl | rfl
      all_goals
        exact ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          ⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have works := AdapterRecordProgram.recordWorks
  cases quote
  all_goals rcases four with rfl | rfl | rfl | rfl
  · exact records works.customBase (ready _ _ _ ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩) custom
  · exact records works.pythBase (ready _ _ _ ⟨.inl rfl, .inr (.inl ⟨rfl, rfl⟩)⟩) (pyth false)
  · exact records works.chainlinkBase (ready _ _ _ ⟨.inl rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩) chainlink
  · exact records works.switchboardBase (ready _ _ _ ⟨.inl rfl, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩) switchboard
  · exact records works.customQuote (ready _ _ _ ⟨.inr rfl, .inl ⟨rfl, rfl⟩⟩) custom
  · exact records works.pythQuote (ready _ _ _ ⟨.inr rfl, .inr (.inl ⟨rfl, rfl⟩)⟩) (pyth true)
  · exact records works.chainlinkQuote (ready _ _ _ ⟨.inr rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩) chainlink
  · exact records works.switchboardQuote (ready _ _ _ ⟨.inr rfl, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩) switchboard

/-! ### Crank -/

/-- SPL Token and System as the model has them; every other program, so the stand-in Core, accepts. -/
def accepting : VerifyCpiHandler := fun mem inv =>
  if isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv then defaultCpiHandler mem inv else (0, mem)

theorem accepting_allowed : CpiPolicyNested pid accepting := by
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other _ run => ?_⟩
  · have builtin : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv :=
      known.elim (fun k => Or.inr k.1) (fun k => Or.inl k.1)
    simp [accepting, builtin]
  have builtin : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := fun known => by
    have fails := defaultCpiHandler_unmodelled_fails known other
    have same : accepting mem inv = defaultCpiHandler mem inv := by simp [accepting, known]
    rw [← same, run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)
  simp only [accepting, builtin, ↓reduceIte, Prod.mk.injEq, true_and] at run
  subst run
  exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl,
    fun _ _ _ notOurs ours _ _ => absurd ours notOurs⟩

/-- A base side, live or not, with the publication `id` of the price 100, from `time` and looked at in slot `looked`. -/
def recorded (live id time looked : UInt64) : List (Nat × List UInt8) :=
  [(320, u64 id), (328, u64 live), (336, u64 id), (344, u64 100_000_000), (360, u64 time), (368, u64 looked)]

def crankChain (data : ByteArray) (slot : UInt64) : Chain :=
  { chain [adapterAccount data, ⟨market, core, 1_000_000, marketAccount.data, false⟩,
      ⟨core, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩, ⟨authority, systemProgId, 0, ⟨⟨[]⟩⟩, false⟩] with slot := slot }

def crankMetas : List TxAccMeta := [⟨adapter, true⟩, ⟨market, true⟩, ⟨authority, false⟩, ⟨core, false⟩]

def crankIx : ByteArray := ⟨⟨[1]⟩⟩

def crankStart (data : ByteArray) (slot : UInt64) : SvmState :=
  serializeTxWithCpi (crankChain data slot) crankMetas [] crankIx pid accepting

/-- The number of calls of a successful crank, and 0 for a failed one. -/
def callCount (st : SvmState) : Nat :=
  match crankAdapter ACC_MEM_LO st with
  | .ok _ post => post.cpiCalls.length
  | .err _ _ => 0

theorem authority_signs :
    CanonicalBump (Percolator.Oracles.Audit.AdapterInit.seeds adapter) pid authority bump := by
  unfold CanonicalBump
  decide +kernel

theorem runs {feed : UInt8} {afterHours : Bool} (data : ByteArray) (slot : UInt64)
    (one : callCount (crankStart data slot) = 1)
    (bounds : AgaveTxBounds (crankChain data slot) crankMetas [] crankIx)
    (here : (crankChain data slot).acctOrEmpty adapter = adapterAccount data)
    (stored : byteArrayRead data Rec.Adapter.pdaBumpOff.toNat = bump)
    (format : byteArrayRead data Rec.Adapter.feedTypeOff.toNat = feed)
    (hybrid : (byteArrayRead data Rec.Adapter.flagsOff.toNat &&& FLAG_HYBRID_AH != 0) = afterHours)
    (old : freshAt (feed == FEED_PYTH_V2) ⟨slot, 1000⟩
      (Audit.AdapterRecordProgram.wordAt data (Rec.Adapter.baseSeenOff + SideOff.time))
      (Audit.AdapterRecordProgram.wordAt data Rec.Adapter.maxFeedAgeOff) = !afterHours) :
    Percolator.Oracles.Audit.AdapterCrankProgram.Runs feed afterHours := by
  unfold callCount at one
  cases run : crankAdapter ACC_MEM_LO (crankStart data slot) with
  | err _ _ =>
    rw [run] at one
    exact Nat.noConfusion one
  | ok _ post =>
    rw [run] at one
    obtain ⟨made, is⟩ := List.length_eq_one_iff.mp one
    have saw := Saw.of_inputs (c := crankChain data slot) (ms := crankMetas) (sg := []) (ix := crankIx) (pid := pid)
      (n := 4) (Nat.le_refl 4)
    refine ⟨crankChain data slot, commitIx (crankChain data slot) crankMetas [] post, crankMetas, [], crankIx, pid,
      made, _, bounds, ?_, saw, ?_⟩
    · exact ⟨crankStart data slot, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, accepting_allowed, unlinked_nil,
        run, rfl, is⟩
    · have own : (crankChain data slot).acctOrEmpty (crankMetas[0]).key = adapterAccount data := here
      change CanonicalBump _ pid authority
          (byteArrayRead ((crankChain data slot).acctOrEmpty (crankMetas[0]).key).data _) ∧
        byteArrayRead ((crankChain data slot).acctOrEmpty (crankMetas[0]).key).data _ = _ ∧ _
      rw [own]
      exact ⟨stored ▸ authority_signs, format, hybrid, old⟩

/-- The average 100, moved in slot 100, and a look in slot 200 at the publication of slot 100. -/
def hoursData : ByteArray :=
  setup FEED_CUSTOM FLAG_HYBRID_AH ([(296, u64 100_000_000), (312, u64 100)] ++ recorded 0 100 100 200)

theorem hours_succeeds : callCount (crankStart hoursData 200) = 1 := by decide +kernel

theorem crankExample : Percolator.Oracles.Audit.AdapterCrankProgram.Example := by
  refine ⟨?_, ?_, ?_⟩
  · exact runs (setup FEED_CUSTOM 0 (recorded 1 100 100 100)) 100 (by decide +kernel)
      ⟨by decide, by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact runs (setup FEED_PYTH_V2 0 (recorded 1 1000 1000 100)) 100 (by decide +kernel)
      ⟨by decide, by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact runs _ _ hours_succeeds ⟨by decide, by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms initExample
#print axioms recordExample
#print axioms crankExample
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterRuns."

end Percolator.Oracles.Proofs.AdapterRuns
