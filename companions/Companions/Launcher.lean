/-
  Companions.Launcher
  Market launcher and trade-fee splitter: a companion program over unmodified Toly Core (pin `percolator-lean` a653dcf), in the style
  of his companions (`RewardModule`, `InsuranceModule`, `EwmaOracle`).

  Instructions (1-byte opcode, `dispatch` at the end of this file): 0 `InitLauncher`, 1 `LaunchMarket`, 2 `Distribute`,
  3 `Activate`, 4 `BindVault`, 5 `RegisterFeed`, 6 `RetireFeed`, 7 `Unverify`, 8 `RefreshFeed`, 9 `UnverifyMark`. Each is a
  `handle*` function below. Account lists and instruction data: the builders in client/launcher.ts.

  Core facts the design uses (a653dcf, code read): Op 2 `CreateMarket` stores `rewardRecipient` (Core/SimpleOps.lean:137);
  trade fees are credited to `Market.rewardAccrued` (Core/Kernels.lean:857-860); Op 21 `ClaimReward` is signed by
  `rewardRecipient` (Core/VaultOps.lean:243-272); Core also credits it with resolved dust and orphan insurance (Core/Kernels.lean:120-145).
  `LaunchMarket` sets `rewardRecipient` to the canonical PDA `["lspl", record]` of this program (the address and bump
  `sol_try_find_program_address` returns, a point off the ed25519 curve: theorems `LauncherVerify.verifySplitPda_ok`, `verifyCanonicalPda2_offCurve`),
  and `Distribute` splits `rewardAccrued` with the `plan*` functions.

  Reading this file (lane lean-launcher-fix16):
  - The claims of this file are its theorem statements. A theorem's docstring is its label: `THEOREM <id>` or `Lemma`, the name,
    and a MODEL-LEVEL tag where it applies. The kernel checks the statements; CI builds the module (`lake build Companions`,
    refusing `sorry`) and runs ci/axioms.sh (standard axioms).
  - MODEL-LEVEL: a tag that ci/launcher_claims.py computes from the call graph; its docstring (item 2) is the rule. Handlers here:
    `entrypoint`, and each launcher function named `Launcher.<name>`, or reached through `open Companions.Launcher`, in a file of the
    list OTHER in ci/launcher_claims.py (the checker computes the set). Untagged
    theorems include some that name Nat / Int / Prop definitions or structures that no handler reaches; the tag does not mark those.
  - The other comments in this file are layout tags (`-- u64`, `-- Pubkey`), magic-string decodes, one `Op N` line per
    handler and ten section titles (`/-! ## Title -/`). A section title is a Lean command: deleting one changed the ELF hash
    in lane lean-launcher-fix14 (e2e/out/launcher-r14-moddoc-elf.txt). ci/launcher_claims.py checks this in CI; its `gen` mode writes
    ci/launcher-claims.tsv: this header, the theorems with their statements, the section titles and the client lines it lists.
  - Tests: the e2e suites are e2e/launcher-e2e.ts and e2e/launcher-*-e2e.ts (the relay suite run is launcher-relay-e2e.fr6.ts).
    Their runs on the pinned ELF (ci/elf-hashes.txt), beside Toly's six certified ELFs of the pin a653dcf (e2e/e2e-on-core.sh) on the
    live mainnet feature set (tools/live-svm/features), are the lines of e2e/out/launcher-r20-summary.txt; each line names its ELFs and
    test file. launcher-findings9-e2e.ts and launcher-findings10-e2e.ts
    are superseded by launcher-findings11-e2e.ts and are not run; row P0 of launcher-findings4-e2e.ts reads the live devnet Pyth feeds. The native identity cases (ci/check-launcher-identity-native.lean) and their mutants run in CI
    (ci/check-identity-mutants.sh), which also runs the nine unit client identity mutants (ci/check-launcher-client-mutants.sh) and
    the reason-string rows (e2e/launcher-client16-unit.ts). The client mutant cl_noident needs a cluster; its run is the f12cm-red-noident line of
    e2e/out/launcher-r20-summary.txt. Coverage limits: the relay class (class 1) close-and-re-create has
    native cases and no e2e row. The sites of this file in the generated mutant table (ci/launcher-mutants.tsv) are listed with a kill class: a
    proof, the compiler or a named e2e row, or a written equivalence argument (ci/launcher-mutants-equivalent.tsv). Client mutants are separate.
  - The design history (v2-v10, council rounds r1-r17, release round r18): the git log of this file.
-/
import LeanSVM
import Percolator.Layout
import Percolator.InsuranceModule
import Percolator.OracleAdapter
import Companions.FeedRelay
import Percolator.PercolatorVault

namespace Companions.Launcher

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_LCFG : UInt32 := 0x46434C50  -- "PLCF"
def MAGIC_LREC : UInt32 := 0x524D4C50  -- "PLMR"
def TAG_SPLIT  : UInt32 := 0x6C70736C  -- "lspl"
def EVT_LAUNCH     : UInt64 := 91
def EVT_DISTRIBUTE : UInt64 := 92
def EVT_ACTIVATE   : UInt64 := 93
def EVT_BIND_VAULT : UInt64 := 94
def EVT_LP_SHARE   : UInt64 := 95
def EVT_REGISTER   : UInt64 := 96
def EVT_RETIRE     : UInt64 := 97
def EVT_UNVERIFY   : UInt64 := 98
def EVT_REFRESH    : UInt64 := 99
def MAGIC_LREG : UInt32 := 0x52464C50

namespace LErr
  def progMismatch   : UInt64 := 900
  def dexMismatch    : UInt64 := 901
  def mintMismatch   : UInt64 := 902
  def mktMismatch    : UInt64 := 903
  def cfgMismatch    : UInt64 := 904
  def badSplitPda    : UInt64 := 905
  def feeTooLow      : UInt64 := 906
  def badParams      : UInt64 := 907
  def badDestination : UInt64 := 908
  def nothingAccrued : UInt64 := 909
  def birthMismatch  : UInt64 := 910
  def badBufferAuth  : UInt64 := 911
  def badInsuranceAuth : UInt64 := 912
  def badAdapter     : UInt64 := 913
  def feedNotAllowed : UInt64 := 914
  def alreadyActive  : UInt64 := 915
  def vaultAlreadyBound : UInt64 := 916
  def badVault       : UInt64 := 917
  def gateMismatch   : UInt64 := 918
  def notAuthorized  : UInt64 := 919
  def badRelay       : UInt64 := 913
  def oracleTerms    : UInt64 := 1090
  def feedNotPinned  : UInt64 := 1091
  def badVersion     : UInt64 := 1092
  def vaultEmpty     : UInt64 := 1093
  def feedNotRegistered : UInt64 := 1094
  def markTerms      : UInt64 := 1095
  def badRegistry    : UInt64 := 1096
  def stillValid     : UInt64 := 1097
  def deadShares     : UInt64 := 1098
  def notPushFeed    : UInt64 := 1099
  def markOffFeed    : UInt64 := 1130
  def notPinnable    : UInt64 := 1131
  def markResolution : UInt64 := 1132
  def mktNotActive   : UInt64 := 1133
  def markHeadroom   : UInt64 := 1134
  def markStale      : UInt64 := 1135
end LErr

def LP_LOCKUP_FLOOR : UInt64 := 150

def LP_DRIP_MAX : UInt64 := 216_000

/-! ## Canonical oracle terms -/
def CANON_MAX_AGE_SECS  : UInt64 := 60
def CANON_MAX_AGE_SLOTS : UInt64 := 150
def CANON_MAX_CONF_BPS  : UInt64 := 200
def CANON_MIN_CONF_BPS  : UInt64 := 50
def CANON_MIN_ALPHA_BPS : UInt64 := 5_000
def CANON_MIN_DEV_BPS   : UInt64 := 10
def CANON_MIN_MULT_BPS  : UInt64 := 5_000
def CANON_MAX_MULT_BPS  : UInt64 := 20_000
def CANON_MIN_FUND_DT   : UInt64 := 1
def CANON_MAX_FUND_DT   : UInt64 := 600
def LAUNCHER_VERSION    : UInt8 := 10

/-! ## Canonical mark terms -/
def CANON_MIN_STALENESS : UInt64 := 300
def CANON_MAX_STALENESS : UInt64 := 1_500
def CANON_MAX_MARK_AGE  : UInt64 := 150
def CANON_MAX_MARK_DEV_BPS : UInt64 := 200
def CANON_MAX_MARK      : UInt64 := 500_000_000_000
def CANON_MIN_MOVE_BPS  : UInt64 := 2
def CANON_MAX_MOVE_BPS  : UInt64 := 100
def CANON_MAX_FUND_8H_BPS : UInt64 := 100
def CANON_MAX_FUND_STEP_BPS : UInt64 := 5
def LP_DRIP_MIN_STEPS   : UInt64 := 8
def REG_MAX             : UInt64 := 64
def LP_MIN_LIVE_SHARES  : UInt64 := 100_000
def CL_OWNER  : UInt64 := 10
def CL_WRITER : UInt64 := 74
def SB_AUTHORITY : UInt64 := 2056
def SB_FEEDHASH  : UInt64 := 2120

namespace CfgOff
  def size              : UInt64 := 544
  def magic             : UInt64 := 0  -- u32
  def version           : UInt64 := 4  -- u8
  def percProg          : UInt64 := 8  -- Pubkey
  def dex               : UInt64 := 40  -- Pubkey
  def quoteMint         : UInt64 := 72  -- Pubkey
  def protocolOwner     : UInt64 := 104  -- Pubkey
  def insModuleProg     : UInt64 := 136  -- Pubkey
  def oracleAdapterProg : UInt64 := 168  -- Pubkey
  def protocolBps       : UInt64 := 200  -- u64
  def bufferBps         : UInt64 := 208  -- u64
  def minTradeFeeBps    : UInt64 := 216  -- u64
  def bufCooldown       : UInt64 := 224  -- u64
  def bufDelay          : UInt64 := 232  -- u64
  def marketCount       : UInt64 := 240  -- u64
  def feedOwner0        : UInt64 := 248  -- Pubkey
  def feedOwner1        : UInt64 := 280  -- Pubkey
  def feedOwner2        : UInt64 := 312  -- Pubkey
  def betaGateProg      : UInt64 := 344  -- Pubkey
  def feedRelayProg     : UInt64 := 376  -- Pubkey
  def vaultProg         : UInt64 := 416  -- Pubkey
  def lpBps             : UInt64 := 448  -- u64
  def minLpLockup       : UInt64 := 456  -- u64
  def lpDripSlots       : UInt64 := 464  -- u64
  def feedRegistry      : UInt64 := 472  -- Pubkey
  def pythPushProg      : UInt64 := 504
end CfgOff

namespace RegOff
  def size    : UInt64 := 11_328
  def magic   : UInt64 := 0  -- u32
  def version : UInt64 := 4  -- u8
  def count   : UInt64 := 8  -- u64
  def cfg     : UInt64 := 16  -- Pubkey
  def entries : UInt64 := 64
end RegOff

namespace EntOff
  def size        : UInt64 := 176
  def feedAccount : UInt64 := 0  -- Pubkey
  def feedOwner   : UInt64 := 32  -- Pubkey
  def feedId      : UInt64 := 64
  def ctl1        : UInt64 := 96  -- Pubkey
  def ctl2        : UInt64 := 128
  def feedType    : UInt64 := 160  -- u8
  def status      : UInt64 := 161  -- u8
  def shard       : UInt64 := 162  -- u16
  def regSlot     : UInt64 := 168  -- u64
end EntOff

namespace RecOff
  def size          : UInt64 := 272
  def magic         : UInt64 := 0  -- u32
  def splitBump     : UInt64 := 4  -- u8
  def verified      : UInt64 := 5
  def oracleClass   : UInt64 := 6  -- u8
  def oracleBump    : UInt64 := 7  -- u8
  def cfg           : UInt64 := 8  -- Pubkey
  def market        : UInt64 := 40  -- Pubkey
  def creator       : UInt64 := 72  -- Pubkey
  def marketId      : UInt64 := 104  -- u64
  def protocolBps   : UInt64 := 112
  def cumProtocol   : UInt64 := 120  -- u64
  def cumCreator    : UInt64 := 128  -- u64
  def distributions : UInt64 := 136  -- u64
  def launchSlot    : UInt64 := 144  -- u64
  def tradeFeeBps   : UInt64 := 152  -- u64
  def bufferBps     : UInt64 := 160  -- u64
  def cumBuffer     : UInt64 := 168  -- u64
  def adapterCfg    : UInt64 := 176  -- Pubkey
  def lpPortfolio   : UInt64 := 208  -- Pubkey
  def lpBps         : UInt64 := 240  -- u64
  def cumLp         : UInt64 := 248  -- u64
  def heldLp        : UInt64 := 256  -- u64
  def lastLpSlot    : UInt64 := 264  -- u64
end RecOff

namespace LaunchIx
  def size         : UInt64 := 184
  def bump         : UInt64 := 1
  def bufBump      : UInt64 := 2
  def oracleClass  : UInt64 := 3  -- u8
  def oracleBump   : UInt64 := 4  -- u8
  def initPrice    : UInt64 := 8
  def imBps        : UInt64 := 16
  def mmBps        : UInt64 := 24
  def liqFeeBps    : UInt64 := 32
  def tradeFeeBps  : UInt64 := 40
  def maxMoveBps   : UInt64 := 48
  def maxOi        : UInt64 := 56
  def maxStaleness : UInt64 := 64
  def minMm        : UInt64 := 72
  def fundingCfg   : UInt64 := 80
  def insuranceAuth : UInt64 := 88  -- Pubkey
  def bufferAuth   : UInt64 := 120  -- Pubkey
  def oracleCfg    : UInt64 := 152  -- Pubkey
end LaunchIx

/-- Lemma `launcher_layout_sizes_valid`. -/
theorem launcher_layout_sizes_valid :
    CfgOff.lpDripSlots + 8 ≤ CfgOff.feedRegistry ∧ CfgOff.pythPushProg + 32 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    RegOff.entries + REG_MAX * EntOff.size = RegOff.size ∧ EntOff.regSlot + 8 = EntOff.size ∧ EntOff.size % 8 == 0 ∧
    RecOff.lastLpSlot + 8 = RecOff.size ∧ RecOff.size % 8 == 0 ∧
    LaunchIx.oracleCfg + 32 = LaunchIx.size := by
  decide

/-! ## Fee split model -/
def protocolShareNat (avail bps : Nat) : Nat := (avail * bps) / 10_000

def creatorShareNat (avail bps : Nat) : Nat := avail - protocolShareNat avail bps

/-- THEOREM 1 (`split_conserves`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem split_conserves (avail bps : Nat) (hbps : bps ≤ 10_000) :
    protocolShareNat avail bps ≤ avail ∧
    protocolShareNat avail bps + creatorShareNat avail bps = avail := by
  unfold creatorShareNat protocolShareNat
  have hm : avail * bps ≤ avail * 10_000 := Nat.mul_le_mul_left avail hbps
  have hd : (avail * bps) / 10_000 ≤ avail := by
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  exact ⟨hd, by omega⟩

/-- THEOREM 2 (`protocol_share_exact`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem protocol_share_exact (avail bps : Nat) :
    protocolShareNat avail bps * 10_000 ≤ avail * bps ∧
    avail * bps < (protocolShareNat avail bps + 1) * 10_000 := by
  unfold protocolShareNat
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  have := Nat.lt_div_mul_add (a := avail * bps) (b := 10_000) (by decide)
  rw [Nat.add_mul, Nat.one_mul]
  exact this

/-- THEOREM 3 (`creator_share_floor`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem creator_share_floor (avail bps : Nat) (hbps : bps ≤ 10_000) :
    creatorShareNat avail bps * 10_000 ≥ avail * (10_000 - bps) := by
  have h1 := (protocol_share_exact avail bps).1
  have h2 := (split_conserves avail bps hbps).2
  have h3 : avail * (10_000 - bps) + avail * bps = avail * 10_000 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hbps]
  have h4 : creatorShareNat avail bps * 10_000 + protocolShareNat avail bps * 10_000 =
      avail * 10_000 := by rw [← Nat.add_mul, Nat.add_comm, h2]
  omega

/-- Lemma `sum_floor_div_le`, MODEL-LEVEL: it names no function a handler reaches. -/
private theorem sum_floor_div_le (D : Nat) (xs : List Nat) :
    (xs.map (fun x => x / D)).sum ≤ xs.sum / D := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hD : D = 0
    · subst hD; simp at ih ⊢; exact ih
    · have hpos : 0 < D := by omega
      have h1 : x / D * D ≤ x := Nat.div_mul_le_self _ _
      have h2 : tl.sum / D * D ≤ tl.sum := Nat.div_mul_le_self _ _
      have h3 : (x / D + tl.sum / D) * D ≤ x + tl.sum := by
        rw [Nat.add_mul]; omega
      have h4 : x / D + tl.sum / D ≤ (x + tl.sum) / D :=
        (Nat.le_div_iff_mul_le hpos).mpr h3
      omega

/-- Lemma `sum_map_mul`, MODEL-LEVEL: it names no function a handler reaches. -/
private theorem sum_map_mul (bps : Nat) (xs : List Nat) :
    (xs.map (fun a => a * bps)).sum = xs.sum * bps := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [List.sum_cons, ih, Nat.add_mul]

/-- THEOREM 4 (`split_additive_bound`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem split_additive_bound (bps : Nat) (xs : List Nat) :
    (xs.map (fun a => protocolShareNat a bps)).sum ≤ protocolShareNat xs.sum bps := by
  have hmap : xs.map (fun a => protocolShareNat a bps) =
      (xs.map (fun a => a * bps)).map (fun x => x / 10_000) := by
    simp [List.map_map, Function.comp_def, protocolShareNat]
  rw [hmap]
  have := sum_floor_div_le 10_000 (xs.map (fun a => a * bps))
  rw [sum_map_mul] at this
  exact this

def bufferShareNat (avail bps : Nat) : Nat := (avail * bps) / 10_000

def creatorShare3Nat (avail pb bb : Nat) : Nat :=
  avail - protocolShareNat avail pb - bufferShareNat avail bb

/-- THEOREM 5 (`split3_conserves`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem split3_conserves (avail pb bb : Nat) (h : pb + bb ≤ 10_000) :
    protocolShareNat avail pb + bufferShareNat avail bb ≤ avail ∧
    protocolShareNat avail pb + bufferShareNat avail bb + creatorShare3Nat avail pb bb = avail := by
  have hsum : protocolShareNat avail pb + bufferShareNat avail bb ≤ avail * (pb + bb) / 10_000 := by
    unfold protocolShareNat bufferShareNat
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h1 := Nat.div_mul_le_self (avail * pb) 10_000
    have h2 := Nat.div_mul_le_self (avail * bb) 10_000
    rw [Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add h1 h2
  have hle : avail * (pb + bb) / 10_000 ≤ avail := by
    have hm : avail * (pb + bb) ≤ avail * 10_000 := Nat.mul_le_mul_left avail h
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  refine ⟨by omega, ?_⟩
  unfold creatorShare3Nat; omega

/-- THEOREM 6 (`split3_extends_v1`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem split3_extends_v1 (avail pb : Nat) :
    bufferShareNat avail 0 = 0 ∧ creatorShare3Nat avail pb 0 = creatorShareNat avail pb := by
  simp [bufferShareNat, creatorShare3Nat, creatorShareNat]

def lpShareNat (avail bps : Nat) : Nat := (avail * bps) / 10_000

def creatorShare4Nat (avail pb bb lb : Nat) : Nat :=
  avail - protocolShareNat avail pb - bufferShareNat avail bb - lpShareNat avail lb

/-- THEOREM 7 (`split4_conserves`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem split4_conserves (avail pb bb lb : Nat) (h : pb + bb + lb ≤ 10_000) :
    protocolShareNat avail pb + bufferShareNat avail bb + lpShareNat avail lb ≤ avail ∧
    protocolShareNat avail pb + bufferShareNat avail bb + lpShareNat avail lb +
      creatorShare4Nat avail pb bb lb = avail := by
  have hsum : protocolShareNat avail pb + bufferShareNat avail bb + lpShareNat avail lb ≤
      avail * (pb + bb + lb) / 10_000 := by
    unfold protocolShareNat bufferShareNat lpShareNat
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h1 := Nat.div_mul_le_self (avail * pb) 10_000
    have h2 := Nat.div_mul_le_self (avail * bb) 10_000
    have h3 := Nat.div_mul_le_self (avail * lb) 10_000
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have hle : avail * (pb + bb + lb) / 10_000 ≤ avail := by
    have hm : avail * (pb + bb + lb) ≤ avail * 10_000 := Nat.mul_le_mul_left avail h
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  refine ⟨by omega, ?_⟩
  unfold creatorShare4Nat; omega

/-- THEOREM 8 (`split4_extends_split3`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem split4_extends_split3 (avail pb bb : Nat) :
    lpShareNat avail 0 = 0 ∧ creatorShare4Nat avail pb bb 0 = creatorShare3Nat avail pb bb := by
  simp [lpShareNat, creatorShare4Nat, creatorShare3Nat]

/-! ## Distribute plan -/
def bpsShare (a bps : UInt64) : UInt64 := (a / 10000) * bps + ((a % 10000) * bps) / 10000

def dripShare (x num den : UInt64) : UInt64 := (x / den) * num + ((x % den) * num) / den

def planProtocol (a pb bb : UInt64) (bufOk : Bool) : UInt64 :=
  if bufOk then bpsShare a pb else bpsShare a pb + bpsShare a bb
def planBuffer (a bb : UInt64) (bufOk : Bool) : UInt64 := if bufOk then bpsShare a bb else 0
def lpBucket (a held lb : UInt64) : UInt64 := held + bpsShare a lb
def planLpProto (a held lb : UInt64) (toProto : Bool) : UInt64 := if toProto then lpBucket a held lb else 0
def dripPay (x num den : UInt64) : UInt64 :=
  if num == 0 then 0 else if x ≤ den then x else dripShare x num den
def planLpPay (a held lb : UInt64) (toProto lpOk : Bool) (num den : UInt64) : UInt64 :=
  if toProto then 0 else if lpOk then dripPay (lpBucket a held lb) num den else 0
def planHeld (a held lb : UInt64) (toProto lpOk : Bool) (num den : UInt64) : UInt64 :=
  if toProto then 0
  else if lpOk then lpBucket a held lb - dripPay (lpBucket a held lb) num den
  else lpBucket a held lb
def planCreator (a pb bb lb : UInt64) : UInt64 := a - bpsShare a pb - bpsShare a bb - bpsShare a lb

/-- Lemma `bpsShare_toNat`. -/
theorem bpsShare_toNat (a bps : UInt64) (h : bps.toNat ≤ 10000) :
    (bpsShare a bps).toNat = a.toNat * bps.toNat / 10000 := by
  have ha := a.toNat_lt
  have hq : (a / 10000).toNat = a.toNat / 10000 := UInt64.toNat_div a 10000
  have hr : (a % 10000).toNat = a.toNat % 10000 := UInt64.toNat_mod a 10000
  have hrl : a.toNat % 10000 < 10000 := Nat.mod_lt _ (by decide)
  have hm1 : (a / 10000 * bps).toNat = a.toNat / 10000 * bps.toNat := by
    rw [UInt64.toNat_mul, hq]
    apply Nat.mod_eq_of_lt
    have : a.toNat / 10000 * bps.toNat ≤ a.toNat / 10000 * 10000 := Nat.mul_le_mul_left _ h
    have := Nat.div_mul_le_self a.toNat 10000
    have : (2:Nat)^64 = 18446744073709551616 := rfl
    omega
  have hm2 : (a % 10000 * bps).toNat = a.toNat % 10000 * bps.toNat := by
    rw [UInt64.toNat_mul, hr]
    apply Nat.mod_eq_of_lt
    have : a.toNat % 10000 * bps.toNat ≤ 10000 * 10000 := Nat.mul_le_mul (Nat.le_of_lt hrl) h
    have : (2:Nat)^64 = 18446744073709551616 := rfl
    omega
  have hd2 : (a % 10000 * bps / 10000).toNat = a.toNat % 10000 * bps.toNat / 10000 := by
    rw [UInt64.toNat_div, hm2]; rfl
  have key : a.toNat * bps.toNat / 10000 = a.toNat / 10000 * bps.toNat + a.toNat % 10000 * bps.toNat / 10000 := by
    have e : a.toNat * bps.toNat = 10000 * (a.toNat / 10000 * bps.toNat) + a.toNat % 10000 * bps.toNat := by
      have := Nat.div_add_mod a.toNat 10000
      calc a.toNat * bps.toNat = (10000 * (a.toNat / 10000) + a.toNat % 10000) * bps.toNat := by rw [this]
        _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]
    rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]
  have hsum : (a / 10000 * bps + a % 10000 * bps / 10000).toNat =
      a.toNat / 10000 * bps.toNat + a.toNat % 10000 * bps.toNat / 10000 := by
    rw [UInt64.toNat_add, hm1, hd2]
    apply Nat.mod_eq_of_lt
    rw [← key]
    have : a.toNat * bps.toNat / 10000 ≤ a.toNat := by
      apply Nat.div_le_of_le_mul
      have := Nat.mul_le_mul_left a.toNat h
      rw [Nat.mul_comm 10000 a.toNat]; exact this
    have : (2:Nat)^64 = 18446744073709551616 := rfl
    omega
  unfold bpsShare; rw [hsum, key]

structure DripOk (num den : UInt64) : Prop where
  le  : num.toNat ≤ den.toNat
  pos : 0 < den.toNat
  fit : den.toNat ≤ 4294967296

/-- Lemma `dripShare_toNat`. -/
theorem dripShare_toNat (x num den : UInt64) (h : DripOk num den) :
    (dripShare x num den).toNat = x.toNat * num.toNat / den.toNat := by
  have hx := x.toNat_lt
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  have hn := h.le
  have h0 := h.pos
  have hd := h.fit
  have hq : (x / den).toNat = x.toNat / den.toNat := UInt64.toNat_div x den
  have hr : (x % den).toNat = x.toNat % den.toNat := UInt64.toNat_mod x den
  have hrl : x.toNat % den.toNat < den.toNat := Nat.mod_lt _ h0
  have hm1 : (x / den * num).toNat = x.toNat / den.toNat * num.toNat := by
    rw [UInt64.toNat_mul, hq]
    apply Nat.mod_eq_of_lt
    have : x.toNat / den.toNat * num.toNat ≤ x.toNat / den.toNat * den.toNat := Nat.mul_le_mul_left _ hn
    have := Nat.div_mul_le_self x.toNat den.toNat
    omega
  have hm2 : (x % den * num).toNat = x.toNat % den.toNat * num.toNat := by
    rw [UInt64.toNat_mul, hr]
    apply Nat.mod_eq_of_lt
    have h1 : x.toNat % den.toNat * num.toNat ≤ x.toNat % den.toNat * den.toNat := Nat.mul_le_mul_left _ hn
    have h2 : x.toNat % den.toNat * den.toNat < den.toNat * den.toNat := Nat.mul_lt_mul_of_pos_right hrl h0
    have h3 : den.toNat * den.toNat ≤ 4294967296 * 4294967296 := Nat.mul_le_mul hd hd
    omega
  have hd2 : (x % den * num / den).toNat = x.toNat % den.toNat * num.toNat / den.toNat := by
    rw [UInt64.toNat_div, hm2]
  have key : x.toNat * num.toNat / den.toNat =
      x.toNat / den.toNat * num.toNat + x.toNat % den.toNat * num.toNat / den.toNat := by
    have e : x.toNat * num.toNat = den.toNat * (x.toNat / den.toNat * num.toNat) + x.toNat % den.toNat * num.toNat := by
      have := Nat.div_add_mod x.toNat den.toNat
      calc x.toNat * num.toNat = (den.toNat * (x.toNat / den.toNat) + x.toNat % den.toNat) * num.toNat := by rw [this]
        _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]
    rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ h0, Nat.add_comm]
  have hle : x.toNat * num.toNat / den.toNat ≤ x.toNat := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_left x.toNat hn
    rw [Nat.mul_comm den.toNat x.toNat]; exact this
  have hsum : (x / den * num + x % den * num / den).toNat =
      x.toNat / den.toNat * num.toNat + x.toNat % den.toNat * num.toNat / den.toNat := by
    rw [UInt64.toNat_add, hm1, hd2]
    apply Nat.mod_eq_of_lt
    rw [← key]
    omega
  unfold dripShare; rw [hsum, key]

structure PlanOk (a held pb bb lb : UInt64) : Prop where
  bps : pb.toNat + bb.toNat + lb.toNat ≤ 10000
  fits : a.toNat + held.toNat < 2^64

/-- Lemma `planCreator_toNat`. -/
theorem planCreator_toNat (a held pb bb lb : UInt64) (h : PlanOk a held pb bb lb) :
    (planCreator a pb bb lb).toNat =
      a.toNat - a.toNat * pb.toNat / 10000 - a.toNat * bb.toNat / 10000 - a.toNat * lb.toNat / 10000 ∧
    a.toNat * pb.toNat / 10000 + a.toNat * bb.toNat / 10000 + a.toNat * lb.toNat / 10000 ≤ a.toNat := by
  have hp := bpsShare_toNat a pb (by have := h.bps; omega)
  have hb := bpsShare_toNat a bb (by have := h.bps; omega)
  have hl := bpsShare_toNat a lb (by have := h.bps; omega)
  have hsum : a.toNat * pb.toNat / 10000 + a.toNat * bb.toNat / 10000 + a.toNat * lb.toNat / 10000 ≤ a.toNat := by
    have := (split4_conserves a.toNat pb.toNat bb.toNat lb.toNat h.bps).1
    simpa only [protocolShareNat, bufferShareNat, lpShareNat] using this
  have s1 : (a - bpsShare a pb).toNat = a.toNat - a.toNat * pb.toNat / 10000 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hp]; omega)), hp]
  have s2 : (a - bpsShare a pb - bpsShare a bb).toNat =
      a.toNat - a.toNat * pb.toNat / 10000 - a.toNat * bb.toNat / 10000 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [s1, hb]; omega)), s1, hb]
  have s3 : (a - bpsShare a pb - bpsShare a bb - bpsShare a lb).toNat =
      a.toNat - a.toNat * pb.toNat / 10000 - a.toNat * bb.toNat / 10000 - a.toNat * lb.toNat / 10000 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [s2, hl]; omega)), s2, hl]
  exact ⟨s3, hsum⟩

/-- Lemma `lpBucket_toNat`. -/
theorem lpBucket_toNat (a held pb bb lb : UInt64) (h : PlanOk a held pb bb lb) :
    (lpBucket a held lb).toNat = held.toNat + a.toNat * lb.toNat / 10000 := by
  have hl := bpsShare_toNat a lb (by have := h.bps; omega)
  have ⟨_, hsum⟩ := planCreator_toNat a held pb bb lb h
  have hfit := h.fits
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  unfold lpBucket; rw [UInt64.toNat_add, hl]; apply Nat.mod_eq_of_lt; omega

/-- Lemma `drip_le`. -/
theorem drip_le (x num den : UInt64) (hd : DripOk num den) :
    (dripShare x num den).toNat ≤ x.toNat ∧
    (x - dripShare x num den).toNat = x.toNat - (dripShare x num den).toNat := by
  have hdr := dripShare_toNat x num den hd
  have hle : x.toNat * num.toNat / den.toNat ≤ x.toNat := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_left x.toNat hd.le
    rw [Nat.mul_comm den.toNat]; exact this
  have h1 : (dripShare x num den).toNat ≤ x.toNat := by rw [hdr]; exact hle
  exact ⟨h1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)⟩

/-- Lemma `dripPay_le`. -/
theorem dripPay_le (x num den : UInt64) (hd : DripOk num den) :
    (dripPay x num den).toNat ≤ x.toNat ∧
    (x - dripPay x num den).toNat = x.toNat - (dripPay x num den).toNat := by
  have h1 : (dripPay x num den).toNat ≤ x.toNat := by
    unfold dripPay
    split
    · simp
    · split
      · exact Nat.le_refl _
      · exact (drip_le x num den hd).1
  exact ⟨h1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)⟩

/-- Lemma `dripPay_bound`. -/
theorem dripPay_bound (x num den : UInt64) (hd : DripOk num den) :
    (dripPay x num den).toNat * den.toNat ≤ x.toNat * num.toNat ∨
      (dripPay x num den = x ∧ x.toNat ≤ den.toNat) := by
  unfold dripPay
  split
  · left; simp
  · split
    · rename_i h; right; exact ⟨rfl, UInt64.le_iff_toNat_le.mp h⟩
    · left; rw [dripShare_toNat x num den hd]; exact Nat.div_mul_le_self _ _

/-- THEOREM 9 (`plan_conserves`). -/
theorem plan_conserves (a held pb bb lb : UInt64) (bufOk toProto lpOk : Bool) (num den : UInt64)
    (h : PlanOk a held pb bb lb) (hd : DripOk num den) :
    (planProtocol a pb bb bufOk).toNat + (planBuffer a bb bufOk).toNat +
      (planLpPay a held lb toProto lpOk num den).toNat + (planLpProto a held lb toProto).toNat +
      (planCreator a pb bb lb).toNat + (planHeld a held lb toProto lpOk num den).toNat = a.toNat + held.toNat := by
  have hp := bpsShare_toNat a pb (by have := h.bps; omega)
  have hb := bpsShare_toNat a bb (by have := h.bps; omega)
  have ⟨hcre, hsum⟩ := planCreator_toNat a held pb bb lb h
  have hbk := lpBucket_toNat a held pb bb lb h
  have ⟨hdl, hsub⟩ := dripPay_le (lpBucket a held lb) num den hd
  have hfit := h.fits
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  have hpb : (bpsShare a pb + bpsShare a bb).toNat = a.toNat * pb.toNat / 10000 + a.toNat * bb.toNat / 10000 := by
    rw [UInt64.toNat_add, hp, hb]; apply Nat.mod_eq_of_lt; omega
  cases bufOk <;> cases toProto <;> cases lpOk <;>
    simp only [planProtocol, planBuffer, planLpPay, planLpProto, planHeld, Bool.false_eq_true, ite_false, ite_true,
      hcre, hpb, hp, hb, hbk, hsub, UInt64.toNat_zero] <;> omega

/-- THEOREM 10 (`plan_creator_independent`). -/
theorem plan_creator_independent (a held pb bb lb : UInt64) (h : PlanOk a held pb bb lb) :
    (planCreator a pb bb lb).toNat = creatorShare4Nat a.toNat pb.toNat bb.toNat lb.toNat := by
  have ⟨hcre, _⟩ := planCreator_toNat a held pb bb lb h
  rw [hcre]; rfl

/-- THEOREM 11 (`plan_lp_kept`). -/
theorem plan_lp_kept (a held pb bb lb : UInt64) (toProto lpOk : Bool) (num den : UInt64)
    (h : PlanOk a held pb bb lb) (hd : DripOk num den) :
    (planLpPay a held lb toProto lpOk num den).toNat + (planLpProto a held lb toProto).toNat +
      (planHeld a held lb toProto lpOk num den).toNat = held.toNat + lpShareNat a.toNat lb.toNat ∧
    (toProto = true → planHeld a held lb toProto lpOk num den = 0) := by
  have hbk := lpBucket_toNat a held pb bb lb h
  have ⟨hdl, hsub⟩ := dripPay_le (lpBucket a held lb) num den hd
  unfold lpShareNat
  refine ⟨?_, fun ht => by subst ht; simp [planHeld]⟩
  cases toProto <;> cases lpOk <;>
    simp only [planLpPay, planLpProto, planHeld, Bool.false_eq_true, ite_false, ite_true, hbk, hsub,
      UInt64.toNat_zero] <;> omega

/-- THEOREM 12 (`plan_drip_bound`). -/
theorem plan_drip_bound (a held pb bb lb : UInt64) (toProto lpOk : Bool) (num den : UInt64)
    (h : PlanOk a held pb bb lb) (hd : DripOk num den) :
    (planLpPay a held lb toProto lpOk num den).toNat * den.toNat ≤
      (held.toNat + a.toNat * lb.toNat / 10000) * num.toNat ∨
    (planLpPay a held lb toProto lpOk num den).toNat ≤ den.toNat := by
  have hbk := lpBucket_toNat a held pb bb lb h
  cases toProto <;> cases lpOk <;>
    simp only [planLpPay, Bool.false_eq_true, ite_false, ite_true, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_le, true_or]
  rcases dripPay_bound (lpBucket a held lb) num den hd with hb | ⟨he, hx⟩
  · left; rw [← hbk]; exact hb
  · right; rw [he]; exact hx

/-- THEOREM 15 (`plan_drip_capped`). -/
theorem plan_drip_capped (a held pb bb lb : UInt64) (toProto lpOk : Bool) (num den : UInt64)
    (h : PlanOk a held pb bb lb) (hd : DripOk num den) (hcap : num.toNat * 8 ≤ den.toNat) :
    (planLpPay a held lb toProto lpOk num den).toNat * 8 ≤ held.toNat + a.toNat * lb.toNat / 10000 ∨
    (planLpPay a held lb toProto lpOk num den).toNat ≤ den.toNat := by
  rcases plan_drip_bound a held pb bb lb toProto lpOk num den h hd with hb | hb
  · left
    have h0 := hd.pos
    have h1 : (planLpPay a held lb toProto lpOk num den).toNat * 8 * den.toNat ≤
        (held.toNat + a.toNat * lb.toNat / 10000) * den.toNat := by
      calc (planLpPay a held lb toProto lpOk num den).toNat * 8 * den.toNat
          = (planLpPay a held lb toProto lpOk num den).toNat * den.toNat * 8 := by rw [Nat.mul_right_comm]
        _ ≤ (held.toNat + a.toNat * lb.toNat / 10000) * num.toNat * 8 := Nat.mul_le_mul_right 8 hb
        _ = (held.toNat + a.toNat * lb.toNat / 10000) * (num.toNat * 8) := by rw [Nat.mul_assoc]
        _ ≤ (held.toNat + a.toNat * lb.toNat / 10000) * den.toNat := Nat.mul_le_mul_left _ hcap
    exact Nat.le_of_mul_le_mul_right h1 h0
  · right; exact hb

/-- THEOREM 16 (`plan_dust_drains`). -/
theorem plan_dust_drains (a held pb bb lb num den : UInt64) (h : PlanOk a held pb bb lb) (hn : 0 < num.toNat)
    (hx : held.toNat + a.toNat * lb.toNat / 10000 ≤ den.toNat) :
    planHeld a held lb false true num den = 0 := by
  have hbk := lpBucket_toNat a held pb bb lb h
  have hne : (num == 0) = false := by
    cases hq : (num == 0)
    · rfl
    · have := (beq_iff_eq.mp hq); subst this; simp at hn
  have hle : lpBucket a held lb ≤ den := UInt64.le_iff_toNat_le.mpr (by rw [hbk]; exact hx)
  simp only [planHeld, Bool.false_eq_true, ite_false, ite_true, dripPay, hne, hle, UInt64.sub_self]

/-- THEOREM 16a (`plan_no_elapsed_no_drip`). -/
theorem plan_no_elapsed_no_drip (a held lb den : UInt64) :
    planLpPay a held lb false true 0 den = 0 ∧ planHeld a held lb false true 0 den = lpBucket a held lb := by
  simp [planLpPay, planHeld, dripPay]

/-- THEOREM 13 (`plan_drip_full`). -/
theorem plan_drip_full (a held pb bb lb den : UInt64) (h : PlanOk a held pb bb lb) (hd : DripOk den den) :
    planHeld a held lb false true den den = 0 ∧
    (planLpPay a held lb false true den den).toNat = held.toNat + a.toNat * lb.toNat / 10000 := by
  have hbk := lpBucket_toNat a held pb bb lb h
  have hdr := dripShare_toNat (lpBucket a held lb) den den hd
  have hfull : (lpBucket a held lb).toNat * den.toNat / den.toNat = (lpBucket a held lb).toNat :=
    Nat.mul_div_cancel _ hd.pos
  have heqs : dripShare (lpBucket a held lb) den den = lpBucket a held lb :=
    UInt64.toNat_inj.mp (by rw [hdr, hfull])
  have hne : (den == 0) = false := by
    cases hq : (den == 0)
    · rfl
    · have := (beq_iff_eq.mp hq); subst this; have := hd.pos; simp at this
  have heq : dripPay (lpBucket a held lb) den den = lpBucket a held lb := by
    unfold dripPay; rw [hne]; simp only [Bool.false_eq_true, ite_false]
    split
    · rfl
    · exact heqs
  refine ⟨?_, ?_⟩
  · simp only [planHeld, Bool.false_eq_true, ite_false, ite_true, heq, UInt64.sub_self]
  · simp only [planLpPay, Bool.false_eq_true, ite_false, ite_true, heq, hbk]

/-- THEOREM 14 (`plan_extends_split4`). -/
theorem plan_extends_split4 (a pb bb lb den : UInt64) (h : PlanOk a 0 pb bb lb) (hd : DripOk den den) :
    (planProtocol a pb bb true).toNat = protocolShareNat a.toNat pb.toNat ∧
    (planBuffer a bb true).toNat = bufferShareNat a.toNat bb.toNat ∧
    (planLpPay a 0 lb false true den den).toNat = lpShareNat a.toNat lb.toNat ∧
    (planCreator a pb bb lb).toNat = creatorShare4Nat a.toNat pb.toNat bb.toNat lb.toNat := by
  refine ⟨?_, ?_, ?_, plan_creator_independent a 0 pb bb lb h⟩
  · simp only [planProtocol, ite_true]; exact bpsShare_toNat a pb (by have := h.bps; omega)
  · simp only [planBuffer, ite_true]; exact bpsShare_toNat a bb (by have := h.bps; omega)
  · have := (plan_drip_full a 0 pb bb lb den h hd).2
    rw [this]; simp [lpShareNat]

/-! ## Runtime helpers -/
/-! ## Mark state -/
def withinStepNat (p t mv : Nat) : Prop := (if p ≥ t then p - t else t - p) ≤ p * mv / 10_000

/-- THEOREM 17 (`mark_synced_bounds`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem mark_synced_bounds (p t mv : Nat) (h : withinStepNat p t mv) :
    p * (10_000 - mv) ≤ t * 10_000 ∧ t * 10_000 ≤ p * (10_000 + mv) := by
  unfold withinStepNat at h
  have hd : p * mv / 10_000 * 10_000 ≤ p * mv := Nat.div_mul_le_self _ _
  rw [Nat.mul_sub, Nat.mul_add]
  generalize p * mv / 10_000 = d at h hd
  generalize p * mv = q at hd ⊢
  split at h <;> omega

def stepU (p mv : UInt64) : UInt64 := p * mv / BPS_DEN
def withinStepU (p t mv : UInt64) : Bool := (if p ≥ t then p - t else t - p) ≤ stepU p mv
def resolvedU (p mv : UInt64) : Bool := stepU p (mv >>> 1) ≥ 1
def headroomU (p mv : UInt64) : Bool := stepU p (mv >>> 1) ≥ 2
def markAgeU (curSlot lastSlot : UInt64) : UInt64 := if curSlot ≥ lastSlot then curSlot - lastSlot else 0
def markLiveU (st : UInt8) (p mv age lim : UInt64) : Bool :=
  st == STATUS_ACTIVE && p ≤ CANON_MAX_MARK && mv ≤ CANON_MAX_MOVE_BPS && age ≤ lim && headroomU p mv
def markAgeLimitU (cls : UInt8) (ms : UInt64) : UInt64 :=
  if cls == 1 then ms - (ms >>> 4) else CANON_MAX_MARK_AGE
def distU (x y : UInt64) : UInt64 := if x ≥ y then x - y else y - x
def markBandU (p t : UInt64) : Bool :=
  p ≤ MAX_PRICE && t ≤ MAX_PRICE && distU p t * BPS_DEN ≤ CANON_MAX_MARK_DEV_BPS * t
/-! ## Reading classes -/
def READ_OK         : UInt8 := 0
def READ_GAP        : UInt8 := 1
def READ_UNREADABLE : UInt8 := 2
def CANON_GRACE_SECS : UInt64 := 120
def CANON_GRACE_SLOTS : UInt64 := 316
def graceAgeU (m : UInt64) : UInt64 := if m ≤ 0xFFFFFFFFFFFFFFFF - CANON_GRACE_SECS then m + CANON_GRACE_SECS else 0xFFFFFFFFFFFFFFFF
def tolyFreshU (curTs pubTime m : UInt64) : Bool :=
  (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
    ((curTs >= pubTime && (curTs - pubTime) <= m) || (pubTime > curTs && (pubTime - curTs) <= 30))
def pastGraceU (curTs pubTime g : UInt64) : Bool := pubTime ≤ curTs && curTs - pubTime > g
def pythScaleRawSpec (rawPrice rawConf : UInt64) (rawExpo : UInt32) : Bool × UInt64 × UInt64 :=
  if !(rawPrice > 0 && (rawPrice >>> 63) == 0) then (false, 0, 0)
  else if (rawExpo &&& 0x80000000) != 0 then
    let negExp := (0 - rawExpo).toUInt64
    if negExp > 18 then (false, 0, 0)
    else if negExp == 6 then (true, rawPrice, rawConf)
    else if negExp > 6 then
      let dv := OracleAdapter.pow10Loop 1 (negExp - 6)
      (true, rawPrice / dv, rawConf / dv + (if rawConf % dv != 0 then 1 else 0))
    else
      let mult := OracleAdapter.pow10Loop 1 (6 - negExp)
      let pr := rawPrice * mult
      let cf := rawConf * mult
      (pr / mult == rawPrice && cf / mult == rawConf, pr, cf)
  else
    let posExp := rawExpo.toUInt64
    if posExp > 6 then (false, 0, 0)
    else
      let mult := OracleAdapter.pow10Loop 1 (posExp + 6)
      let pr := rawPrice * mult
      let cf := rawConf * mult
      (pr / mult == rawPrice && (rawConf == 0 || cf / mult == rawConf), pr, cf)
def pythScaleRawU (rawPrice rawConf : UInt64) (rawExpo : UInt32) : Bool × UInt64 × UInt64 :=
  let valid := rawPrice > 0 && (rawPrice >>> 63) == 0
  let neg := (rawExpo &&& 0x80000000) != 0
  let negExp := (0 - rawExpo).toUInt64
  let posExp := rawExpo.toUInt64
  let mode : UInt64 :=
    if !valid then 0
    else if neg then (if negExp > 18 then 0 else if negExp == 6 then 1 else if negExp > 6 then 2 else 3)
    else (if posExp > 6 then 0 else 4)
  let k : UInt64 := if mode == 2 then negExp - 6 else if mode == 3 then 6 - negExp else if mode == 4 then posExp + 6 else 0
  let m := OracleAdapter.pow10Loop 1 k
  let pr : UInt64 := if mode == 0 then 0 else if mode == 2 then rawPrice / m else rawPrice * m
  let cf : UInt64 := if mode == 0 then 0 else if mode == 2 then rawConf / m + (if rawConf % m != 0 then 1 else 0) else rawConf * m
  let ok : Bool := mode != 0 && (mode <= 2 || (pr / m == rawPrice && ((mode == 3 && cf / m == rawConf) ||
    (mode == 4 && (rawConf == 0 || cf / m == rawConf)))))
  (ok, pr, cf)
def pythScaleU (rawPrice rawConf : UInt64) (rawExpo : UInt32) : Bool × UInt64 × UInt64 :=
  let r := pythScaleRawU rawPrice rawConf rawExpo
  (r.1 && r.2.1 > 0 && r.2.1 ≤ MAX_PRICE, r.2.1, r.2.2)
/-- Lemma `pow10Loop_one_zero`. -/
theorem pow10Loop_one_zero : OracleAdapter.pow10Loop 1 0 = 1 := by
  rw [OracleAdapter.pow10Loop]; simp
/-- Lemma `pythScaleRawU_eq_spec`, MODEL-LEVEL: no handler reaches `pythScaleRawSpec`. -/
theorem pythScaleRawU_eq_spec (a c : UInt64) (e : UInt32) : pythScaleRawU a c e = pythScaleRawSpec a c e := by
  unfold pythScaleRawU pythScaleRawSpec
  generalize (0 - e).toUInt64 = n
  generalize e.toUInt64 = q
  generalize (e &&& 0x80000000 != 0) = neg
  generalize (a > 0 && (a >>> 63) == 0) = valid
  cases valid
  · simp
  · cases neg
    · by_cases h1 : q > 6 <;> simp [h1]
    · by_cases h1 : n > 18 <;> by_cases h2 : n = 6 <;> by_cases h3 : n > 6 <;> simp [h1, h2, h3, pow10Loop_one_zero]
def printClassU (old fresh good : Bool) : UInt8 :=
  if old then READ_UNREADABLE else if fresh && good then READ_OK else READ_GAP
def holdHorizonU (cls : UInt8) (ms : UInt64) : UInt64 := if cls == 1 then FeedRelay.holdDtOf ms else 0
def unverifyAgeLimitU (cls : UInt8) (ms : UInt64) : UInt64 :=
  let h := holdHorizonU cls ms
  let g := if h ≤ 0xFFFFFFFFFFFFFFFF - CANON_GRACE_SLOTS then h + CANON_GRACE_SLOTS else 0xFFFFFFFFFFFFFFFF
  let m := markAgeLimitU cls ms
  if m ≤ g then g else m
@[inline] def worstU (a b : UInt8) : UInt8 := if a ≥ b then a else b
def UM_KEEP       : UInt8 := 0
def UM_STRIP_STATE : UInt8 := 1
def UM_STRIP_UNREADABLE : UInt8 := 2
def UM_STRIP_BAND : UInt8 := 3
def unverifyDecideU (live : Bool) (k : UInt8) (p t : UInt64) : UInt8 :=
  if !live then UM_STRIP_STATE
  else if k == READ_UNREADABLE then UM_STRIP_UNREADABLE
  else if k == READ_OK && !markBandU p t then UM_STRIP_BAND
  else UM_KEEP
def verifiedRuleU (live : Bool) (k : UInt8) (p t : UInt64) : Bool := live && k == READ_OK && markBandU p t
@[inline] def identityU (ex dx mi oa : Bool) : Bool := ex && dx && mi && oa
def UM_STRIP_IDENTITY : UInt8 := 4
def op9DecideU (ident live : Bool) (k : UInt8) (p t : UInt64) : UInt8 :=
  if !ident then UM_STRIP_IDENTITY else unverifyDecideU live k p t
def op9ShortDecideU (ident live : Bool) : UInt8 :=
  if !ident then UM_STRIP_IDENTITY else if !live then UM_STRIP_STATE else UM_KEEP
def verifiedNowRuleU (ident live : Bool) (k : UInt8) (p t : UInt64) : Bool := ident && verifiedRuleU live k p t
@[inline] def launchStaleOkU (cls : UInt8) (ms : UInt64) : Bool := cls != 0 || ms ≥ CANON_GRACE_SLOTS
def ewmaTermsU (alpha maxDev mv : UInt64) : Bool :=
  alpha == 0 || (alpha >= CANON_MIN_ALPHA_BPS && alpha <= BPS_DEN &&
    (maxDev == 0 || (maxDev >= CANON_MIN_DEV_BPS && maxDev <= BPS_DEN && alpha * maxDev >= mv * BPS_DEN)))

/-- Lemma `ewmaTermsU_spec`. -/
theorem ewmaTermsU_spec (alpha maxDev mv : UInt64) (hm : mv.toNat ≤ 10_000) (h : ewmaTermsU alpha maxDev mv = true)
    (ha : alpha ≠ 0) :
    5_000 ≤ alpha.toNat ∧ alpha.toNat ≤ 10_000 ∧ (maxDev.toNat = 0 ∨ mv.toNat * 10_000 ≤ alpha.toNat * maxDev.toNat) := by
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  unfold ewmaTermsU at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, ha, false_or] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' : 5_000 ≤ alpha.toNat := UInt64.le_iff_toNat_le.mp h1
  have h2' : alpha.toNat ≤ 10_000 := UInt64.le_iff_toNat_le.mp h2
  refine ⟨h1', h2', ?_⟩
  rcases h3 with h3 | ⟨⟨_, h4⟩, h5⟩
  · left; rw [h3]; rfl
  · right
    have h4' : maxDev.toNat ≤ 10_000 := UInt64.le_iff_toNat_le.mp h4
    have e1 : (alpha * maxDev).toNat = alpha.toNat * maxDev.toNat := by
      rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
      have : alpha.toNat * maxDev.toNat ≤ 10_000 * 10_000 := Nat.mul_le_mul h2' h4'
      omega
    have e2 : (mv * BPS_DEN).toNat = mv.toNat * 10_000 := by
      rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt; have : BPS_DEN.toNat = 10_000 := rfl; rw [this]; omega
    have := UInt64.le_iff_toNat_le.mp h5
    rw [e1, e2] at this; exact this

/-- Lemma `stepU_toNat`. -/
theorem stepU_toNat (p mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (hm : mv.toNat ≤ 10_000) :
    (stepU p mv).toNat = p.toNat * mv.toNat / 10_000 := by
  unfold stepU
  have hmul : (p * mv).toNat = p.toNat * mv.toNat := by
    rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
    have : p.toNat * mv.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul hp hm
    have : (2:Nat)^64 = 18446744073709551616 := rfl
    omega
  rw [UInt64.toNat_div, hmul]; rfl

/-- Lemma `withinStepU_iff`. -/
theorem withinStepU_iff (p t mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (hm : mv.toNat ≤ 10_000) :
    withinStepU p t mv = true ↔ withinStepNat p.toNat t.toNat mv.toNat := by
  unfold withinStepU withinStepNat
  have hs := stepU_toNat p mv hp hm
  rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, hs]
  by_cases h : p ≥ t
  · have h' : p.toNat ≥ t.toNat := UInt64.le_iff_toNat_le.mp h
    simp only [h, h', ite_true, UInt64.toNat_sub_of_le _ _ h]
  · have h' : ¬ p.toNat ≥ t.toNat := fun hh => h (UInt64.le_iff_toNat_le.mpr hh)
    have hlt : p ≤ t := UInt64.le_iff_toNat_le.mpr (by omega)
    simp only [h, h', ite_false, UInt64.toNat_sub_of_le _ _ hlt]

/-- Lemma `resolvedU_iff`, MODEL-LEVEL: no handler reaches `resolvedU`. -/
theorem resolvedU_iff (p mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (hm : mv.toNat ≤ 10_000) :
    resolvedU p mv = true ↔ 10_000 ≤ p.toNat * (mv.toNat / 2) := by
  unfold resolvedU
  have hsh : (mv >>> 1).toNat = mv.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hs := stepU_toNat p (mv >>> 1) hp (by rw [hsh]; omega)
  rw [hsh] at hs
  rw [decide_eq_true_iff, ge_iff_le, UInt64.le_iff_toNat_le, hs]
  have h1 : (1:UInt64).toNat = 1 := rfl
  rw [h1, Nat.le_div_iff_mul_le (by decide)]

/-- Lemma `headroomU_iff`. -/
theorem headroomU_iff (p mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (hm : mv.toNat ≤ 10_000) :
    headroomU p mv = true ↔ 20_000 ≤ p.toNat * (mv.toNat / 2) := by
  unfold headroomU
  have hsh : (mv >>> 1).toNat = mv.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hs := stepU_toNat p (mv >>> 1) hp (by rw [hsh]; omega)
  rw [hsh] at hs
  rw [decide_eq_true_iff, ge_iff_le, UInt64.le_iff_toNat_le, hs]
  have h2 : (2:UInt64).toNat = 2 := rfl
  rw [h2, Nat.le_div_iff_mul_le (by decide)]

/-- Lemma `headroomU_resolved`, MODEL-LEVEL: no handler reaches `resolvedU`. -/
theorem headroomU_resolved (p mv : UInt64) (h : headroomU p mv = true) : resolvedU p mv = true := by
  unfold headroomU at h; unfold resolvedU
  simp only [decide_eq_true_eq, ge_iff_le] at h ⊢
  rw [UInt64.le_iff_toNat_le] at h ⊢
  have e1 : (1:UInt64).toNat = 1 := rfl
  have e2 : (2:UInt64).toNat = 2 := rfl
  omega

/-- THEOREM 22 (`headroom_keeps_resolution`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem headroom_keeps_resolution (p q h : Nat) (hh : 20_000 ≤ p * h) (hq : p ≤ 2 * q) : 10_000 ≤ q * h := by
  have : p * h ≤ 2 * q * h := Nat.mul_le_mul_right h hq
  rw [Nat.mul_assoc] at this; omega

/-- Lemma `markAgeU_toNat`. -/
theorem markAgeU_toNat (c l : UInt64) : (markAgeU c l).toNat = c.toNat - l.toNat := by
  unfold markAgeU
  by_cases h : c ≥ l
  · simp only [h, ite_true]; rw [UInt64.toNat_sub_of_le _ _ h]
  · have h' : ¬ l.toNat ≤ c.toNat := fun hh => h (UInt64.le_iff_toNat_le.mpr hh)
    simp only [h, ite_false]; show (0:UInt64).toNat = _; rw [show (0:UInt64).toNat = 0 from rfl]; omega

/-- THEOREM 23 (`activate_checks_live`). -/
theorem activate_checks_live (st : UInt8) (p mv age lim : UInt64) (hs : st = STATUS_ACTIVE) (hp : p ≤ CANON_MAX_MARK)
    (hm : mv ≤ CANON_MAX_MOVE_BPS) (ha : age ≤ lim) (hh : headroomU p mv = true) :
    markLiveU st p mv age lim = true := by
  unfold markLiveU; simp [hs, hp, hm, ha, hh]

/-- THEOREM 24 (`stale_not_live`). -/
theorem stale_not_live (st : UInt8) (p mv age lim : UInt64) (ha : lim < age) : markLiveU st p mv age lim = false := by
  unfold markLiveU
  have : ¬ age ≤ lim := fun h => absurd (UInt64.lt_of_lt_of_le ha h) (UInt64.lt_irrefl _)
  simp [this]

/-- THEOREM 25 (`ceiling_not_live`). -/
theorem ceiling_not_live (st : UInt8) (p mv age lim : UInt64) (hp : CANON_MAX_MARK < p) : markLiveU st p mv age lim = false := by
  unfold markLiveU
  have : ¬ p ≤ CANON_MAX_MARK := fun h => absurd (UInt64.lt_of_lt_of_le hp h) (UInt64.lt_irrefl _)
  simp [this]

/-- THEOREM 26 (`relay_age_window`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem relay_age_window (ms fdt : Nat) (h1 : 300 ≤ ms) (h2 : ms ≤ 1_500) (hf : 2 * fdt ≤ ms) :
    FeedRelay.holdDtNat ms + 18 ≤ ms - ms / 16 ∧ ms - ms / 16 + 18 ≤ ms ∧ fdt < ms - ms / 16 := by
  unfold FeedRelay.holdDtNat
  have hm : max 1 (ms / 8) = ms / 8 := by simp only [Nat.max_def]; split <;> omega
  rw [hm]; omega

/-- Lemma `markAgeLimitU_cases`. -/
theorem markAgeLimitU_cases (cls : UInt8) (ms : UInt64) :
    markAgeLimitU cls ms = (if cls = 1 then ms - (ms >>> 4) else CANON_MAX_MARK_AGE) := by
  unfold markAgeLimitU; by_cases h : cls = 1 <;> simp [h]

/-- THEOREM 18 (`synced_crank_lands_on_feed`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem synced_crank_lands_on_feed (p t mv : Nat) (ht : 1 ≤ t) (h : withinStepNat p t mv) :
    (OracleAdapter.clampedStepNat p t mv).1 = t := by
  unfold withinStepNat at h; unfold OracleAdapter.clampedStepNat
  generalize p * mv / 10_000 = m at h ⊢
  by_cases h1 : t ≥ p
  · simp only [h1, ite_true]; split at h <;> omega
  · simp only [h1, ite_false]; split at h
    · split <;> omega
    · omega

/-- THEOREM 19 (`resolved_crank_moves`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem resolved_crank_moves (p t eff : Nat) (hr : 10_000 ≤ p * eff) (hne : t ≠ p) (ht : 1 ≤ t) :
    (if t ≥ p then p < (OracleAdapter.clampedStepNat p t eff).1 ∧ (OracleAdapter.clampedStepNat p t eff).1 ≤ t
     else t ≤ (OracleAdapter.clampedStepNat p t eff).1 ∧ (OracleAdapter.clampedStepNat p t eff).1 < p) := by
  unfold OracleAdapter.clampedStepNat
  have hm : 1 ≤ p * eff / 10_000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  generalize p * eff / 10_000 = m at hm ⊢
  by_cases h1 : t ≥ p
  · simp only [h1, ite_true]; omega
  · simp only [h1, ite_false]; split <;> omega

def ewmaCeilNat (prev spot a : Nat) : Nat :=
  if prev = 0 ∨ a = 0 ∨ a ≥ 10_000 then spot
  else if spot > prev then prev + min (((spot - prev) * a + 9_999) / 10_000) (spot - prev)
  else prev - min (((prev - spot) * a + 9_999) / 10_000) (prev - spot)

/-- THEOREM 20 (`ewmaBlendU64_toNat`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem ewmaBlendU64_toNat (prev spot a : UInt64) (hp : prev.toNat ≤ 1_000_000_000_000) (hs : spot.toNat ≤ 1_000_000_000_000)
    (ha : a.toNat ≤ 10_000) :
    (OracleAdapter.ewmaBlendU64 prev spot a).toNat = ewmaCeilNat prev.toNat spot.toNat a.toNat := by
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  have hB : (BPS_DEN).toNat = 10_000 := rfl
  unfold OracleAdapter.ewmaBlendU64 ewmaCeilNat
  by_cases h0 : prev = 0 ∨ a = 0 ∨ a ≥ BPS_DEN
  · have h0' : prev.toNat = 0 ∨ a.toNat = 0 ∨ a.toNat ≥ 10_000 := by
      rcases h0 with h | h | h
      · left; rw [h]; rfl
      · right; left; rw [h]; rfl
      · right; right; rw [← hB]; exact UInt64.le_iff_toNat_le.mp h
    have : (prev == 0 || a == 0 || a >= BPS_DEN) = true := by
      rcases h0 with h | h | h <;> simp [h]
    simp only [this, ite_true, h0', ite_true]
  · have h0' : ¬ (prev.toNat = 0 ∨ a.toNat = 0 ∨ a.toNat ≥ 10_000) := by
      intro h; apply h0
      rcases h with h | h | h
      · left; exact UInt64.toNat_inj.mp (by rw [h]; rfl)
      · right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl)
      · right; right; exact UInt64.le_iff_toNat_le.mpr (by rw [hB]; exact h)
    have : (prev == 0 || a == 0 || a >= BPS_DEN) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not]
      exact ⟨⟨fun h => h0 (Or.inl h), fun h => h0 (Or.inr (Or.inl h))⟩, fun h => h0 (Or.inr (Or.inr h))⟩
    simp only [this, Bool.false_eq_true, ite_false, h0', ite_false]
    have ha' : a.toNat < 10_000 := by omega
    by_cases h1 : spot > prev
    · have h1' : spot.toNat > prev.toNat := UInt64.lt_iff_toNat_lt.mp h1
      simp only [h1, h1', ite_true]
      have hd : (spot - prev).toNat = spot.toNat - prev.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h1)
      have hm : ((spot - prev) * a).toNat = (spot.toNat - prev.toNat) * a.toNat := by
        rw [UInt64.toNat_mul, hd]; apply Nat.mod_eq_of_lt
        have : (spot.toNat - prev.toNat) * a.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul (by omega) ha
        omega
      have hq : (((spot - prev) * a + (BPS_DEN - 1)) / BPS_DEN).toNat = ((spot.toNat - prev.toNat) * a.toNat + 9_999) / 10_000 := by
        rw [UInt64.toNat_div, UInt64.toNat_add, hm]
        have : (BPS_DEN - 1).toNat = 9_999 := rfl
        rw [this, hB, Nat.mod_eq_of_lt]
        have : (spot.toNat - prev.toNat) * a.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul (by omega) ha
        omega
      generalize ((spot - prev) * a + (BPS_DEN - 1)) / BPS_DEN = q at hq ⊢
      by_cases h2 : q < spot - prev
      · have h2' : q.toNat < spot.toNat - prev.toNat := by rw [← hd]; exact UInt64.lt_iff_toNat_lt.mp h2
        simp only [h2, ite_true]
        rw [UInt64.toNat_add, hq, Nat.mod_eq_of_lt (by omega)]; omega
      · have h2' : ¬ q.toNat < spot.toNat - prev.toNat := by rw [← hd]; exact fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [h2, ite_false]
        rw [UInt64.toNat_add, hd, Nat.mod_eq_of_lt (by omega)]; omega
    · have h1' : ¬ spot.toNat > prev.toNat := fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h)
      have hle : spot ≤ prev := UInt64.le_iff_toNat_le.mpr (by omega)
      simp only [h1, h1', ite_false]
      have hd : (prev - spot).toNat = prev.toNat - spot.toNat := UInt64.toNat_sub_of_le _ _ hle
      have hm : ((prev - spot) * a).toNat = (prev.toNat - spot.toNat) * a.toNat := by
        rw [UInt64.toNat_mul, hd]; apply Nat.mod_eq_of_lt
        have : (prev.toNat - spot.toNat) * a.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul (by omega) ha
        omega
      have hq : (((prev - spot) * a + (BPS_DEN - 1)) / BPS_DEN).toNat = ((prev.toNat - spot.toNat) * a.toNat + 9_999) / 10_000 := by
        rw [UInt64.toNat_div, UInt64.toNat_add, hm]
        have : (BPS_DEN - 1).toNat = 9_999 := rfl
        rw [this, hB, Nat.mod_eq_of_lt]
        have : (prev.toNat - spot.toNat) * a.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul (by omega) ha
        omega
      generalize ((prev - spot) * a + (BPS_DEN - 1)) / BPS_DEN = q at hq ⊢
      by_cases h2 : q < prev - spot
      · have h2' : q.toNat < prev.toNat - spot.toNat := by rw [← hd]; exact UInt64.lt_iff_toNat_lt.mp h2
        simp only [h2, ite_true]
        have hql : q ≤ prev := UInt64.le_iff_toNat_le.mpr (by omega)
        rw [UInt64.toNat_sub_of_le _ _ hql, hq]; omega
      · have h2' : ¬ q.toNat < prev.toNat - spot.toNat := by rw [← hd]; exact fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [h2, ite_false]
        have hql : prev - spot ≤ prev := UInt64.le_iff_toNat_le.mpr (by rw [hd]; omega)
        rw [UInt64.toNat_sub_of_le _ _ hql, hd]; omega

def ewmaClampNat (prev raw d : Nat) : Nat :=
  if d > 0 ∧ prev > 0 then
    if raw > prev then (if raw - prev > (prev * d + 9_999) / 10_000 then prev + (prev * d + 9_999) / 10_000 else raw)
    else (if prev - raw > (prev * d + 9_999) / 10_000 then
            (if prev > (prev * d + 9_999) / 10_000 then prev - (prev * d + 9_999) / 10_000 else 1) else raw)
  else raw

def distN (x y : Nat) : Nat := if x ≥ y then x - y else y - x

/-- Lemma `markBandU_iff`. -/
theorem markBandU_iff (p t : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (ht : t.toNat ≤ 1_000_000_000_000) :
    markBandU p t = true ↔ distN p.toNat t.toNat * 10_000 ≤ 200 * t.toNat := by
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  have hpu : p ≤ MAX_PRICE := UInt64.le_iff_toNat_le.mpr (by rw [show MAX_PRICE.toNat = 1_000_000_000_000 from rfl]; exact hp)
  have htu : t ≤ MAX_PRICE := UInt64.le_iff_toNat_le.mpr (by rw [show MAX_PRICE.toNat = 1_000_000_000_000 from rfl]; exact ht)
  have hd : (distU p t).toNat = distN p.toNat t.toNat := by
    unfold distU distN
    by_cases h : p ≥ t
    · have h' : p.toNat ≥ t.toNat := UInt64.le_iff_toNat_le.mp h
      simp only [h, h', ite_true, UInt64.toNat_sub_of_le _ _ h]
    · have h' : ¬ p.toNat ≥ t.toNat := fun hh => h (UInt64.le_iff_toNat_le.mpr hh)
      have hlt : p ≤ t := UInt64.le_iff_toNat_le.mpr (by omega)
      simp only [h, h', ite_false, UInt64.toNat_sub_of_le _ _ hlt]
  have hdle : distN p.toNat t.toNat ≤ 1_000_000_000_000 := by unfold distN; split <;> omega
  have e1 : (distU p t * BPS_DEN).toNat = distN p.toNat t.toNat * 10_000 := by
    rw [UInt64.toNat_mul, hd, show BPS_DEN.toNat = 10_000 from rfl]; apply Nat.mod_eq_of_lt; rw [h64]; omega
  have e2 : (CANON_MAX_MARK_DEV_BPS * t).toNat = 200 * t.toNat := by
    rw [UInt64.toNat_mul, show CANON_MAX_MARK_DEV_BPS.toNat = 200 from rfl]; apply Nat.mod_eq_of_lt; rw [h64]; omega
  unfold markBandU
  simp only [hpu, htu, decide_true, Bool.true_and, decide_eq_true_eq, UInt64.le_iff_toNat_le, e1, e2]

/-- THEOREM 29 (`band_bounds`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem band_bounds (p t : Nat) (h : distN p t * 10_000 ≤ 200 * t) :
    t * 9_800 ≤ p * 10_000 ∧ p * 10_000 ≤ t * 10_200 := by
  unfold distN at h
  split at h <;> omega

/-- THEOREM 30 (`within_step_band`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem within_step_band (p t mv : Nat) (hm : mv ≤ 100) (h : withinStepNat p t mv) : distN p t * 10_000 ≤ 200 * t := by
  unfold withinStepNat at h; unfold distN
  have h1 : p * mv / 10_000 * 10_000 ≤ p * mv := Nat.div_mul_le_self _ _
  have h2 : p * mv ≤ p * 100 := Nat.mul_le_mul_left p hm
  generalize p * mv / 10_000 = s at h h1
  generalize p * mv = q at h1 h2
  have h3 : s * 100 ≤ p := by omega
  clear h1 h2
  split at h <;> split <;> omega

/-- THEOREM 30u (`withinStepU_band`). -/
theorem withinStepU_band (p t mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (ht : t.toNat ≤ 1_000_000_000_000)
    (hm : mv.toNat ≤ 100) (h : withinStepU p t mv = true) : markBandU p t = true := by
  rw [markBandU_iff p t hp ht]
  exact within_step_band p.toNat t.toNat mv.toNat hm ((withinStepU_iff p t mv hp (by omega)).mp h)

/-- THEOREM 31 (`unverify_unreadable_strips`). -/
theorem unverify_unreadable_strips (p t : UInt64) : unverifyDecideU true READ_UNREADABLE p t = UM_STRIP_UNREADABLE := by
  unfold unverifyDecideU; simp [READ_UNREADABLE]

/-- THEOREM 32 (`unverify_gap_keeps`). -/
theorem unverify_gap_keeps (p t : UInt64) : unverifyDecideU true READ_GAP p t = UM_KEEP := by
  unfold unverifyDecideU; simp [READ_GAP, READ_UNREADABLE, READ_OK]

/-- THEOREM 33 (`unverify_readable_band_iff`). -/
theorem unverify_readable_band_iff (p t : UInt64) : unverifyDecideU true READ_OK p t ≠ UM_KEEP ↔ markBandU p t = false := by
  unfold unverifyDecideU
  cases h : markBandU p t <;> simp [READ_OK, READ_UNREADABLE, UM_KEEP, UM_STRIP_BAND]

/-- THEOREM 33n (`unverify_keep_readable_bounds`). -/
theorem unverify_keep_readable_bounds (p t : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (ht : t.toNat ≤ 1_000_000_000_000)
    (h : unverifyDecideU true READ_OK p t = UM_KEEP) :
    t.toNat * 9_800 ≤ p.toNat * 10_000 ∧ p.toNat * 10_000 ≤ t.toNat * 10_200 := by
  have hb : markBandU p t = true := by
    cases hb : markBandU p t
    · exact absurd h ((unverify_readable_band_iff p t).mpr hb)
    · rfl
  exact band_bounds _ _ ((markBandU_iff p t hp ht).mp hb)

/-- THEOREM 34 (`verified_now_not_strippable`). -/
theorem verified_now_not_strippable (live : Bool) (k : UInt8) (p t : UInt64) (h : verifiedRuleU live k p t = true) :
    unverifyDecideU live k p t = UM_KEEP := by
  unfold verifiedRuleU at h; unfold unverifyDecideU
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hl, hk⟩, hb⟩ := h
  subst hl; subst hk; simp [hb, READ_OK, READ_UNREADABLE]

/-- THEOREM 34b (`verified_now_needs_readable`). -/
theorem verified_now_needs_readable (live : Bool) (k : UInt8) (p t : UInt64) (h : k ≠ READ_OK) : verifiedRuleU live k p t = false := by
  unfold verifiedRuleU; simp [h]

/-- THEOREM 35 (`print_class_spec`). -/
theorem print_class_spec (o f g : Bool) :
    (printClassU o f g = READ_UNREADABLE ↔ o = true) ∧
    (printClassU o f g = READ_OK ↔ o = false ∧ f = true ∧ g = true) ∧
    (printClassU o f g = READ_GAP ↔ o = false ∧ (f = false ∨ g = false)) := by
  cases o <;> cases f <;> cases g <;> decide

/-- THEOREM 36 (`past_grace_iff`). -/
theorem past_grace_iff (c p g : UInt64) : pastGraceU c p g = true ↔ p.toNat ≤ c.toNat ∧ g.toNat < c.toNat - p.toNat := by
  unfold pastGraceU
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := UInt64.le_iff_toNat_le.mp h1
    have h2' := UInt64.lt_iff_toNat_lt.mp h2
    rw [UInt64.toNat_sub_of_le _ _ h1] at h2'
    exact ⟨h1', h2'⟩
  · rintro ⟨h1, h2⟩
    have h1' : p ≤ c := UInt64.le_iff_toNat_le.mpr h1
    refine ⟨h1', ?_⟩
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [UInt64.toNat_sub_of_le _ _ h1']
    exact h2

/-- Lemma `grace_edges`. -/
theorem grace_edges : pastGraceU 1000 821 (graceAgeU 60) = false ∧ pastGraceU 1000 820 (graceAgeU 60) = false ∧
    pastGraceU 1000 819 (graceAgeU 60) = true ∧ pastGraceU 1000 1031 (graceAgeU 60) = false := by decide

/-- THEOREM 37 (`pyth_scale_range`). -/
theorem pyth_scale_range (a c : UInt64) (e : UInt32) (h : (pythScaleU a c e).1 = true) :
    0 < (pythScaleU a c e).2.1.toNat ∧ (pythScaleU a c e).2.1.toNat ≤ 1_000_000_000_000 := by
  have hM : MAX_PRICE.toNat = 1_000_000_000_000 := by decide
  unfold pythScaleU at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  exact ⟨UInt64.lt_iff_toNat_lt.mp h1, hM ▸ UInt64.le_iff_toNat_le.mp h2⟩

/-- THEOREM 38 (`unverify_strip_prod009`). -/
theorem unverify_strip_prod009 (o f g : Bool) (p t : UInt64) :
    unverifyDecideU true (printClassU o f g) p t ≠ UM_KEEP ↔ (o = true ∨ (f = true ∧ g = true ∧ markBandU p t = false)) := by
  cases o <;> cases f <;> cases g <;> cases h : markBandU p t <;>
    simp [unverifyDecideU, printClassU, h, READ_OK, READ_GAP, READ_UNREADABLE, UM_KEEP, UM_STRIP_BAND, UM_STRIP_UNREADABLE]

/-- THEOREM 38b (`worst_unreadable_iff`). -/
theorem worst_unreadable_iff (a b : UInt8) (ha : a ≤ READ_UNREADABLE) (hb : b ≤ READ_UNREADABLE) :
    worstU a b = READ_UNREADABLE ↔ (a = READ_UNREADABLE ∨ b = READ_UNREADABLE) := by
  unfold worstU
  have ha' := UInt8.le_iff_toNat_le.mp ha; have hb' := UInt8.le_iff_toNat_le.mp hb
  split <;> rename_i h
  · have h' := UInt8.le_iff_toNat_le.mp h
    constructor
    · intro e; exact Or.inl e
    · rintro (e | e)
      · exact e
      · subst e; exact UInt8.toNat_inj.mp (by simp [READ_UNREADABLE] at ha' h' ⊢; omega)
  · have h' : ¬ b.toNat ≤ a.toNat := fun x => h (UInt8.le_iff_toNat_le.mpr x)
    constructor
    · intro e; exact Or.inr e
    · rintro (e | e)
      · subst e; exact absurd (by simp [READ_UNREADABLE] at hb' ⊢; omega) h'
      · exact e

/-- Lemma `markLiveU_mono`. -/
theorem markLiveU_mono (st : UInt8) (p mv age lim lim' : UInt64) (hl : lim ≤ lim') (h : markLiveU st p mv age lim = true) :
    markLiveU st p mv age lim' = true := by
  unfold markLiveU at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, UInt64.le_trans h4 hl⟩, h5⟩

/-- Lemma `op9_age_limit_ge`. -/
theorem op9_age_limit_ge (cls : UInt8) (ms : UInt64) : markAgeLimitU cls ms ≤ unverifyAgeLimitU cls ms := by
  have hmax : ∀ m g : UInt64, m ≤ (if m ≤ g then g else m) := fun m g => by
    split
    · assumption
    · exact UInt64.le_refl _
  unfold unverifyAgeLimitU
  exact hmax _ _

/-- Lemma `op9_age_canonical`. -/
theorem op9_age_canonical (ms : UInt64) : unverifyAgeLimitU 0 ms = 316 := by
  unfold unverifyAgeLimitU holdHorizonU markAgeLimitU; rfl

/-- Lemma `op9_relay_limits`. -/
theorem op9_relay_limits : unverifyAgeLimitU 1 300 = 579 ∧ unverifyAgeLimitU 1 600 = 841 ∧ unverifyAgeLimitU 1 1500 = 1629 ∧
    FeedRelay.holdDtOf 300 = 263 ∧ FeedRelay.holdDtOf 600 = 525 ∧ FeedRelay.holdDtOf 1500 = 1313 ∧
    markAgeLimitU 1 300 = 282 ∧ markAgeLimitU 1 600 = 563 ∧ markAgeLimitU 1 1500 = 1407 := by decide

/-- Lemma `holdDtOf_toNat`. -/
theorem holdDtOf_toNat (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    (FeedRelay.holdDtOf ms).toNat = ms.toNat - ms.toNat / 8 := by
  have hs : (ms >>> 3).toNat = ms.toNat / 8 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hw : ¬ (ms >>> 3 < 1) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; simp at this; omega
  have hgt : ms >>> 3 < ms := UInt64.lt_iff_toNat_lt.mpr (by rw [hs]; omega)
  unfold FeedRelay.holdDtOf
  simp only [hw, ite_false, gt_iff_lt, hgt, ite_true]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hgt), hs]

/-- Lemma `holdDtOf_eq_nat`. -/
theorem holdDtOf_eq_nat (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    (FeedRelay.holdDtOf ms).toNat = FeedRelay.holdDtNat ms.toNat := by
  rw [holdDtOf_toNat ms h1 h2]; unfold FeedRelay.holdDtNat; rw [Nat.max_eq_right (by omega)]

/-- THEOREM 39d (`relay_hold_horizon_open`). -/
theorem relay_hold_horizon_open (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) (minFundDt dt : Nat)
    (hf : 2 * minFundDt ≤ ms.toNat) (hdt : (holdHorizonU 1 ms).toNat ≤ dt) (pu ha tl ft ow owW : Bool) (pc rb nd ch fe : Nat) :
    0 < dt ∧ FeedRelay.gateRefuses dt minFundDt (FeedRelay.holdDtNat ms.toNat) pu ha tl ft ow owW pc rb nd ch fe = false := by
  have hh : (holdHorizonU 1 ms).toNat = FeedRelay.holdDtNat ms.toNat := by
    unfold holdHorizonU; simp only [show ((1 : UInt8) == 1) = true from rfl, ite_true]; exact holdDtOf_eq_nat ms h1 h2
  rw [hh] at hdt
  have hv : FeedRelay.holdDtNat ms.toNat = ms.toNat - ms.toNat / 8 := by
    unfold FeedRelay.holdDtNat; rw [Nat.max_eq_right (by omega)]
  refine ⟨by omega, FeedRelay.gate_open_after_hold dt minFundDt _ pu ha tl ft ow owW pc rb nd ch fe (by omega) hdt⟩

/-- Lemma `markAgeLimitU_relay_toNat`. -/
theorem markAgeLimitU_relay_toNat (ms : UInt64) : (markAgeLimitU 1 ms).toNat = ms.toNat - ms.toNat / 16 := by
  have hs : (ms >>> 4).toNat = ms.toNat / 16 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hle : ms >>> 4 ≤ ms := UInt64.le_iff_toNat_le.mpr (by rw [hs]; omega)
  unfold markAgeLimitU; simp only [show ((1 : UInt8) == 1) = true from rfl, ite_true]
  rw [UInt64.toNat_sub_of_le _ _ hle, hs]

/-- Lemma `holdHorizon_toNat`. -/
theorem holdHorizon_toNat (cls : UInt8) (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    (holdHorizonU cls ms).toNat = if cls = 1 then ms.toNat - ms.toNat / 8 else 0 := by
  unfold holdHorizonU
  by_cases hc : cls = 1
  · subst hc; simp only [show ((1 : UInt8) == 1) = true from rfl, ite_true]; exact holdDtOf_toNat ms h1 h2
  · simp [hc]

/-- Lemma `op9_limit_canonical`. -/
theorem op9_limit_canonical (cls : UInt8) (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    (unverifyAgeLimitU cls ms).toNat = (holdHorizonU cls ms).toNat + 316 := by
  have hh := holdHorizon_toNat cls ms h1 h2
  have hhb : (holdHorizonU cls ms).toNat ≤ 1500 := by rw [hh]; split <;> omega
  have hG : CANON_GRACE_SLOTS.toNat = 316 := by decide
  have hnov : holdHorizonU cls ms ≤ 0xFFFFFFFFFFFFFFFF - CANON_GRACE_SLOTS :=
    UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ (by decide)]; rw [hG]; simp; omega)
  have hadd : (holdHorizonU cls ms + CANON_GRACE_SLOTS).toNat = (holdHorizonU cls ms).toNat + 316 := by
    rw [UInt64.toNat_add, hG]; exact Nat.mod_eq_of_lt (by omega)
  have hm : markAgeLimitU cls ms ≤ holdHorizonU cls ms + CANON_GRACE_SLOTS := by
    apply UInt64.le_iff_toNat_le.mpr; rw [hadd]
    by_cases hc : cls = 1
    · subst hc; rw [markAgeLimitU_relay_toNat, hh]; simp; omega
    · have : markAgeLimitU cls ms = CANON_MAX_MARK_AGE := by unfold markAgeLimitU; simp [hc]
      rw [this]; have : CANON_MAX_MARK_AGE.toNat = 150 := by decide
      omega
  unfold unverifyAgeLimitU
  simp only [hnov, ite_true, hm]
  exact hadd

/-- THEOREM 34c (`verified_now_not_strippable_ages`). -/
theorem verified_now_not_strippable_ages (st : UInt8) (p mv age : UInt64) (cls : UInt8) (ms : UInt64) (k : UInt8) (t : UInt64)
    (h : verifiedRuleU (markLiveU st p mv age (markAgeLimitU cls ms)) k p t = true) :
    unverifyDecideU (markLiveU st p mv age (unverifyAgeLimitU cls ms)) k p t = UM_KEEP := by
  have hl : markLiveU st p mv age (markAgeLimitU cls ms) = true := by
    unfold verifiedRuleU at h; simp only [Bool.and_eq_true] at h; exact h.1.1
  have hl' := markLiveU_mono st p mv age _ _ (op9_age_limit_ge cls ms) hl
  rw [hl']; rw [hl] at h; exact verified_now_not_strippable true k p t h

/-- Lemma `grace_canonical`. -/
theorem grace_canonical : graceAgeU CANON_MAX_AGE_SECS = 180 ∧ CANON_GRACE_SECS = 120 ∧ CANON_GRACE_SLOTS = 316 := by decide

/-- THEOREM 39a (`account_grace_no_readable`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem account_grace_no_readable (posted : List Nat) (cur now m G : Nat) (hnew : ∀ p ∈ posted, p ≤ cur)
    (hgrace : m + G < now - cur) : ∀ p ∈ posted, ∀ t, now - G ≤ t → ¬ t ≤ p + m := by
  intro p hp t ht h
  have := hnew p hp
  omega

/-- THEOREM 39b (`state_grace_no_readable`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem state_grace_no_readable (readable : Nat → Prop) (last now hold G : Nat)
    (honest : ∀ s, last + hold ≤ s → s ≤ now → readable s → s ≤ last) (hage : hold + G < now - last) :
    ∀ s, now - G ≤ s → s ≤ now → ¬ readable s := by
  intro s h1 h2 hr
  have := honest s (by omega) h2 hr
  omega

/-- THEOREM 39c (`grace_slots_secs`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem grace_slots_secs (tsMs : Nat → Nat) (hslot : ∀ a b, a ≤ b → tsMs a + 380 * (b - a) ≤ tsMs b) (now s : Nat) (hs : s ≤ now)
    (hw : tsMs now ≤ tsMs s + 120_000) : now - CANON_GRACE_SLOTS.toNat ≤ s := by
  have h := hslot s now hs
  have hg : CANON_GRACE_SLOTS.toNat = 316 := by decide
  rw [hg]; omega

/-- THEOREM 39 (`op9_state_strip_120s`). -/
theorem op9_state_strip_120s (cls : UInt8) (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) (readable : Nat → Prop)
    (tsMs : Nat → Nat) (last now : Nat) (hslot : ∀ a b, a ≤ b → tsMs a + 380 * (b - a) ≤ tsMs b)
    (honest : ∀ s, last + (holdHorizonU cls ms).toNat ≤ s → s ≤ now → readable s → s ≤ last)
    (hage : (unverifyAgeLimitU cls ms).toNat < now - last) :
    ∀ s, s ≤ now → tsMs now ≤ tsMs s + 120_000 → ¬ readable s := by
  rw [op9_limit_canonical cls ms h1 h2] at hage
  intro s hs hw
  have hg := grace_slots_secs tsMs hslot now s hs hw
  have hgs : CANON_GRACE_SLOTS.toNat = 316 := by decide
  rw [hgs] at hg
  exact state_grace_no_readable readable last now (holdHorizonU cls ms).toNat 316 honest hage s hg hs

/-! ## Market identity -/
/-- THEOREM 40 (`identity_iff`). -/
theorem identity_iff (ex dx mi oa : Bool) : identityU ex dx mi oa = true ↔ ex = true ∧ dx = true ∧ mi = true ∧ oa = true := by
  unfold identityU; cases ex <;> cases dx <;> cases mi <;> cases oa <;> decide

/-- THEOREM 40a (`op9_identity_strips`), MODEL-LEVEL: no handler reaches `UM_STRIP_IDENTITY` / `op9DecideU` / `op9ShortDecideU`. -/
theorem op9_identity_strips (live : Bool) (k : UInt8) (p t : UInt64) :
    op9DecideU false live k p t = UM_STRIP_IDENTITY ∧ op9ShortDecideU false live = UM_STRIP_IDENTITY ∧ UM_STRIP_IDENTITY ≠ UM_KEEP := by
  refine ⟨rfl, rfl, by decide⟩

/-- THEOREM 40b (`op9_identity_conservative`), MODEL-LEVEL: no handler reaches `op9DecideU` / `op9ShortDecideU`. -/
theorem op9_identity_conservative (live : Bool) (k : UInt8) (p t : UInt64) :
    op9DecideU true live k p t = unverifyDecideU live k p t ∧ (op9ShortDecideU true live = UM_KEEP ↔ live = true) := by
  refine ⟨rfl, ?_⟩; cases live <;> decide

/-- THEOREM 40c (`verified_now_identity`), MODEL-LEVEL: no handler reaches `verifiedNowRuleU`. -/
theorem verified_now_identity (live : Bool) (k : UInt8) (p t : UInt64) :
    verifiedNowRuleU false live k p t = false ∧ verifiedNowRuleU true live k p t = verifiedRuleU live k p t := by
  constructor <;> rfl

/-- THEOREM 40d (`verified_now_identity_not_strippable`), MODEL-LEVEL: no handler reaches `op9DecideU` / `verifiedNowRuleU`. -/
theorem verified_now_identity_not_strippable (ident : Bool) (st : UInt8) (p mv age : UInt64) (cls : UInt8) (ms : UInt64) (k : UInt8)
    (t : UInt64) (h : verifiedNowRuleU ident (markLiveU st p mv age (markAgeLimitU cls ms)) k p t = true) :
    op9DecideU ident (markLiveU st p mv age (unverifyAgeLimitU cls ms)) k p t = UM_KEEP := by
  cases ident
  · simp [verifiedNowRuleU] at h
  · exact verified_now_not_strippable_ages st p mv age cls ms k t h

/-- THEOREM 40e (`dex_ids_distinct`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem dex_ids_distinct (start i j : Nat) (h : i ≠ j) : start + i ≠ start + j := by omega

/-- THEOREM 41 (`adapter_grace_in_winddown`). -/
theorem adapter_grace_in_winddown (ms : UInt64) (h : launchStaleOkU 0 ms = true) :
    (unverifyAgeLimitU 0 ms).toNat ≤ ms.toNat := by
  have hl : (316 : UInt64) ≤ ms := by
    unfold launchStaleOkU at h; simp at h; exact h
  rw [op9_age_canonical]; exact UInt64.le_iff_toNat_le.mp hl

/-- THEOREM 41a (`launch_stale_edges`). -/
theorem launch_stale_edges : launchStaleOkU 0 315 = false ∧ launchStaleOkU 0 316 = true ∧ launchStaleOkU 1 300 = true := by decide

/-- THEOREM 41b (`relay_limit_above_ms`). -/
theorem relay_limit_above_ms (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    ms.toNat < (unverifyAgeLimitU 1 ms).toNat := by
  rw [op9_limit_canonical 1 ms h1 h2, holdHorizon_toNat 1 ms h1 h2]; simp; omega

def activateOkU (ident : Bool) (cls : UInt8) (ms : UInt64) : Bool := ident && launchStaleOkU cls ms

/-- THEOREM 40f (`activate_grant_identity`), MODEL-LEVEL: no handler reaches `activateOkU`. -/
theorem activate_grant_identity (ident : Bool) (cls : UInt8) (ms : UInt64) (h : activateOkU ident cls ms = true) :
    ident = true ∧ (cls = 0 → CANON_GRACE_SLOTS ≤ ms) := by
  unfold activateOkU launchStaleOkU at h
  simp at h
  refine ⟨h.1, fun hc => ?_⟩
  rcases h.2 with h2 | h2
  · exact absurd hc h2
  · exact h2

/-- THEOREM 40g (`activate_then_op9_no_identity_strip`), MODEL-LEVEL: no handler reaches `UM_STRIP_IDENTITY` / `activateOkU` / `op9DecideU` / `op9ShortDecideU`. -/
theorem activate_then_op9_no_identity_strip (ident : Bool) (cls : UInt8) (ms : UInt64) (live : Bool) (k : UInt8) (p t : UInt64)
    (h : activateOkU ident cls ms = true) :
    op9DecideU ident live k p t = unverifyDecideU live k p t ∧ op9ShortDecideU ident live ≠ UM_STRIP_IDENTITY := by
  have hi := (activate_grant_identity ident cls ms h).1
  subst hi
  refine ⟨rfl, ?_⟩
  unfold op9ShortDecideU UM_STRIP_IDENTITY UM_STRIP_STATE UM_KEEP
  cases live <;> decide

/-- THEOREM 28 (`ewma_synced_fixed`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem ewma_synced_fixed (p a d : Nat) : ewmaClampNat p p d = p ∧ ewmaCeilNat p p a = p := by
  constructor
  · unfold ewmaClampNat
    split
    · split <;> split <;> omega
    · rfl
  · unfold ewmaCeilNat
    split
    · rfl
    · split <;> omega

/-- Lemma `ceil_half`, MODEL-LEVEL: it names no function a handler reaches. -/
theorem ceil_half (x a : Nat) (ha : 5_000 ≤ a) : x ≤ 2 * ((x * a + 9_999) / 10_000) := by
  have h1 : x * 5_000 ≤ x * a := Nat.mul_le_mul_left _ ha
  have h2 := Nat.lt_div_mul_add (a := x * a + 9_999) (b := 10_000) (by decide)
  have h3 : (x * a + 9_999) / 10_000 * 10_000 + 10_000 > x * a + 9_999 := by
    have := Nat.div_add_mod (x * a + 9_999) 10_000; have := Nat.mod_lt (x * a + 9_999) (show 10_000 > 0 by decide); omega
  omega

/-- Lemma `blend_half`, MODEL-LEVEL: it names no function a handler reaches. -/
theorem blend_half (prev c a : Nat) (hp : 1 ≤ prev) (ha : 5_000 ≤ a) :
    2 * distN (ewmaCeilNat prev c a) c ≤ distN prev c ∧
    distN (ewmaCeilNat prev c a) c + distN prev (ewmaCeilNat prev c a) = distN prev c := by
  unfold ewmaCeilNat distN
  by_cases h0 : prev = 0 ∨ a = 0 ∨ a ≥ 10_000
  · simp only [h0, ite_true]; split <;> omega
  · simp only [h0, ite_false]
    by_cases h1 : c > prev
    · simp only [h1, ite_true]
      have := ceil_half (c - prev) a ha
      generalize ((c - prev) * a + 9_999) / 10_000 = q at this ⊢
      split <;> split <;> split <;> omega
    · simp only [h1, ite_false]
      have := ceil_half (prev - c) a ha
      generalize ((prev - c) * a + 9_999) / 10_000 = q at this ⊢
      split <;> split <;> split <;> omega

/-- Lemma `blend_reach`, MODEL-LEVEL: it names no function a handler reaches. -/
theorem blend_reach (prev c a k C : Nat) (ha2 : a ≤ 10_000)
    (hC : distN prev c = C) (hk : k ≤ C * a) :
    k / 10_000 ≤ distN prev (ewmaCeilNat prev c a) := by
  have hq : k / 10_000 ≤ (C * a + 9_999) / 10_000 := Nat.div_le_div_right (by omega)
  have hca : C * a ≤ C * 10_000 := Nat.mul_le_mul_left _ ha2
  have hkC : k / 10_000 ≤ C := by
    have : k / 10_000 ≤ (C * 10_000) / 10_000 := Nat.div_le_div_right (by omega)
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  unfold ewmaCeilNat; unfold distN at hC ⊢
  by_cases h0 : prev = 0 ∨ a = 0 ∨ a ≥ 10_000
  · simp only [h0, ite_true]; split at hC <;> split <;> omega
  · simp only [h0, ite_false]
    by_cases h1 : c > prev
    · simp only [h1, ite_true]
      have e : c - prev = C := by split at hC <;> omega
      rw [e]; generalize (C * a + 9_999) / 10_000 = q at hq ⊢
      split <;> omega
    · simp only [h1, ite_false]
      have e : prev - c = C := by split at hC <;> omega
      rw [e]; generalize (C * a + 9_999) / 10_000 = q at hq ⊢
      split <;> omega

/-- Lemma `clamp_up_step`, MODEL-LEVEL: it names no function a handler reaches. -/
theorem clamp_up_step (prev raw C n f : Nat) (hup : raw > prev) (hcl : raw - prev > C)
    (hb : distN n (prev + C) + distN prev n = distN prev (prev + C)) (hr : f ≤ distN prev n) :
    distN n raw + f ≤ distN prev raw := by
  unfold distN at hb hr ⊢
  by_cases h1 : n ≥ prev + C <;> by_cases h2 : prev ≥ n <;> by_cases h3 : prev ≥ prev + C <;> by_cases h4 : n ≥ raw <;>
    by_cases h5 : prev ≥ raw <;> simp only [h1, h2, h3, h4, h5, ite_true, ite_false] at hb hr ⊢ <;> omega

/-- Lemma `clamp_down_step`, MODEL-LEVEL: it names no function a handler reaches. -/
theorem clamp_down_step (prev raw C n f : Nat) (hdn : ¬ raw > prev) (hcl : prev - raw > C) (hpc : prev > C)
    (hb : distN n (prev - C) + distN prev n = distN prev (prev - C)) (hr : f ≤ distN prev n) :
    distN n raw + f ≤ distN prev raw := by
  unfold distN at hb hr ⊢
  by_cases h1 : n ≥ prev - C <;> by_cases h2 : prev ≥ n <;> by_cases h3 : prev ≥ prev - C <;> by_cases h4 : n ≥ raw <;>
    by_cases h5 : prev ≥ raw <;> simp only [h1, h2, h3, h4, h5, ite_true, ite_false] at hb hr ⊢ <;> omega

/-- THEOREM 21 (`ewma_canon_tracks`), MODEL-LEVEL: it names no function a handler reaches. -/
theorem ewma_canon_tracks (prev raw a d mv : Nat) (hp : 1 ≤ prev) (ha : 5_000 ≤ a) (ha2 : a ≤ 10_000)
    (hd : d = 0 ∨ mv * 10_000 ≤ a * d) :
    2 * distN (ewmaCeilNat prev (ewmaClampNat prev raw d) a) raw ≤ distN prev raw ∨
    distN (ewmaCeilNat prev (ewmaClampNat prev raw d) a) raw + prev * mv / 10_000 ≤ distN prev raw := by
  have plain : ewmaClampNat prev raw d = raw → 2 * distN (ewmaCeilNat prev raw a) raw ≤ distN prev raw := fun _ =>
    (blend_half prev raw a hp ha).1
  by_cases hdz : d > 0
  · have hd' : mv * 10_000 ≤ a * d := by omega
    have hCd : prev * d ≤ (prev * d + 9_999) / 10_000 * 10_000 := by
      have := Nat.div_add_mod (prev * d + 9_999) 10_000; have := Nat.mod_lt (prev * d + 9_999) (show 10_000 > 0 by decide); omega
    generalize hCdef : (prev * d + 9_999) / 10_000 = C at hCd
    have hk : prev * mv ≤ C * a := by
      have h1 : prev * mv * 10_000 ≤ prev * (a * d) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hd'
      have h2 : prev * (a * d) = a * (prev * d) := by rw [← Nat.mul_assoc, Nat.mul_comm prev a, Nat.mul_assoc]
      have h3 : a * (prev * d) ≤ a * (C * 10_000) := Nat.mul_le_mul_left _ hCd
      have h4 : a * (C * 10_000) = C * a * 10_000 := by ac_rfl
      have h5 : prev * mv * 10_000 ≤ C * a * 10_000 := by rw [← h4]; exact Nat.le_trans h1 (h2 ▸ h3)
      exact Nat.le_of_mul_le_mul_right h5 (by decide)
    have hC1 : 1 ≤ C := by
      have : 1 ≤ prev * d := Nat.mul_pos hp hdz
      omega
    unfold ewmaClampNat
    simp only [hdz, show prev > 0 by omega, and_self, ite_true]
    rw [hCdef]
    by_cases hup : raw > prev
    · simp only [hup, ite_true]
      by_cases hcl : raw - prev > C
      · simp only [hcl, ite_true]; right
        have hr := blend_reach prev (prev + C) a (prev * mv) C ha2 (by unfold distN; split <;> omega) hk
        have hb := (blend_half prev (prev + C) a hp ha).2
        exact clamp_up_step prev raw C _ _ hup hcl hb hr
      · simp only [hcl, ite_false]; left; exact (blend_half prev raw a hp ha).1
    · simp only [hup, ite_false]
      by_cases hcl : prev - raw > C
      · simp only [hcl, ite_true]
        have hpc : prev > C := by omega
        simp only [hpc, ite_true]; right
        have hr := blend_reach prev (prev - C) a (prev * mv) C ha2 (by unfold distN; split <;> omega) hk
        have hb := (blend_half prev (prev - C) a hp ha).2
        exact clamp_down_step prev raw C _ _ hup hcl hpc hb hr
      · simp only [hcl, ite_false]; left; exact (blend_half prev raw a hp ha).1
  · have : ewmaClampNat prev raw d = raw := by unfold ewmaClampNat; simp [show ¬ d > 0 from hdz]
    left; rw [this]; exact (blend_half prev raw a hp ha).1

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

@[noinline] def clockInto (buf : Ptr) : SolanaM Unit := do
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData

def writeSplitSeeds (sbuf : Ptr) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_SPLIT
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 recKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

@[noinline] def verifyPda3 (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr)
    (err : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250  -- "ProgramD"
  storeU64 buf 16 0x6441646576697265  -- "erivedAd"
  storeU32 buf 24 0x73657264  -- "dres"
  storeU8  buf 28 0x73  -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) err

@[noinline] def pda3Eq (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr) : SolanaM Bool := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250  -- "ProgramD"
  storeU64 buf 16 0x6441646576697265  -- "erivedAd"
  storeU32 buf 24 0x73657264  -- "dres"
  storeU8  buf 28 0x73  -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  if rc != 0 then return false
  return (if (← pubkeyEq outPtr expectPtr) then (1 : UInt64) else 0) == 1

@[inline] def derivePdaL (tag : UInt32) (k1 k2 : Ptr) (k2Len : UInt64) (progId : Ptr) (err : UInt64) : SolanaM Ptr := do
  let buf ← stackAlloc 104
  storeU32 buf 0 tag
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 k1
  storeU64 buf 32 32
  storeU64 buf 40 k2
  storeU64 buf 48 k2Len
  storeU64 buf 56 (buf + 4)
  storeU64 buf 64 1
  let rc ← tryFindProgramAddress (buf + 8) 3 progId (buf + 72) (buf + 4)
  SolanaM.require (rc == 0) err
  return buf

@[noinline] def verifyCanonicalPda2 (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr)
    (err : UInt64) : SolanaM Unit := do
  let buf ← derivePdaL tag keyPtr keyPtr 0 progPtr err
  SolanaM.require (← pubkeyEq (buf + 72) expectPtr) err
  SolanaM.require ((← loadU8 buf 4) == bump) err

def verifySplitPda (mrec splitPda : AccountView) (bump : UInt8) (progId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner splitPda)) LErr.badSplitPda
  verifyCanonicalPda2 TAG_SPLIT (AccountView.keyPtr mrec) bump progId (AccountView.keyPtr splitPda) LErr.badSplitPda

@[noinline] def verifyBufPoolPda (mktKeyPtr : Ptr) (cooldown delay : UInt64) (bump : UInt8)
    (imProgPtr expectPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 128
  let seeds := buf + 24
  let addr  := buf + 88
  let bOut  := buf + 120
  storeU64 buf 0  InsuranceModule.TAG_BUF_POOL
  storeU64 buf 8  cooldown
  storeU64 buf 16 delay
  storeU64 seeds 0  buf;        storeU64 seeds 8  8
  storeU64 seeds 16 mktKeyPtr;  storeU64 seeds 24 32
  storeU64 seeds 32 (buf + 8);  storeU64 seeds 40 8
  storeU64 seeds 48 (buf + 16); storeU64 seeds 56 8
  let nSeeds : UInt64 := if delay > 0 then 4 else 3
  let rc ← tryFindProgramAddress seeds nSeeds imProgPtr addr bOut
  SolanaM.require (rc == 0) LErr.badBufferAuth
  SolanaM.require (← pubkeyEq addr expectPtr) LErr.badBufferAuth
  SolanaM.require ((← loadU8 bOut 0) == bump) LErr.badBufferAuth

@[noinline] def verifyPushPda (shard : UInt16) (fidPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 160
  storeU16 buf 0  shard
  storeU8  buf 2  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  2
  storeU64 vec 16 fidPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 2); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) LErr.notPushFeed

def keyIsZero (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return (a ||| b ||| c ||| d) == 0

def allowEntry (cData : Ptr) (off : UInt64) (keyPtr : Ptr) : SolanaM Bool := do
  if ← keyIsZero (cData + off) then return false
  pubkeyEq (cData + off) keyPtr

def isUpgradeableLoader (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return a == 0xb0a1884e91f6a802 && b == 0x2bae63f73e1510e2 && c == 0xd224c1163db9c200 &&
    d == 0x00008004107a53c0

def requireUpgradeAuthority (progAcc programData authority : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner authority) LErr.notAuthorized
  SolanaM.require (← pubkeyEq (AccountView.keyPtr progAcc) progId) LErr.notAuthorized
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr progAcc)) LErr.notAuthorized
  SolanaM.require ((← AccountView.dataLen progAcc) >= 36) LErr.notAuthorized
  let pa := AccountView.dataPtr progAcc
  SolanaM.require ((← loadU32 pa 0) == 2) LErr.notAuthorized
  SolanaM.require (← pubkeyEq (pa + 4) (AccountView.keyPtr programData)) LErr.notAuthorized
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr programData)) LErr.notAuthorized
  SolanaM.require ((← AccountView.dataLen programData) >= 45) LErr.notAuthorized
  let pd := AccountView.dataPtr programData
  SolanaM.require ((← loadU32 pd 0) == 3) LErr.notAuthorized
  SolanaM.require ((← loadU8 pd 12) == 1) LErr.notAuthorized
  SolanaM.require (← pubkeyEq (pd + 13) (AccountView.keyPtr authority)) LErr.notAuthorized

def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_LCFG) PErr.invalidMagic
  SolanaM.require ((← loadU8 (AccountView.dataPtr cfg) CfgOff.version) == LAUNCHER_VERSION) LErr.badVersion

def checkRec (mrec cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mrec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mrec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mrec) RecOff.magic) == MAGIC_LREC) PErr.invalidMagic
  requireKeyEq (AccountView.dataPtr mrec + RecOff.cfg) (AccountView.keyPtr cfg) LErr.cfgMismatch

def checkRegistry (reg cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr reg) (AccountView.dataPtr cfg + CfgOff.feedRegistry) LErr.badRegistry
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr reg) progId) LErr.badRegistry
  SolanaM.require ((← AccountView.dataLen reg) == RegOff.size) LErr.badRegistry
  let g := AccountView.dataPtr reg
  SolanaM.require ((← loadU32 g RegOff.magic) == MAGIC_LREG) LErr.badRegistry
  requireKeyEq (g + RegOff.cfg) (AccountView.keyPtr cfg) LErr.badRegistry

def regDupLoop (g keyPtr : Ptr) (count i : UInt64) : SolanaM Unit := do
  if h : i >= count then
    return ()
  else
    let e := g + RegOff.entries + i * EntOff.size
    SolanaM.require (!(← pubkeyEq (e + EntOff.feedAccount) keyPtr)) LErr.badRegistry
    regDupLoop g keyPtr count (i + 1)
termination_by (count - i).toNat
decreasing_by
  have hlt : i.toNat < count.toNat := by
    have : ¬ (i >= count) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have hc : count.toNat < 18446744073709551616 := count.toNat_lt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (count - (i + 1)).toNat < (count - i).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

@[noinline] def ctlState (feed : AccountView) (ftype : UInt8) (e : Ptr) : SolanaM UInt64 := do
  if !(← pubkeyEq (AccountView.ownerPtr feed) (e + EntOff.feedOwner)) then return 1
  let dLen ← AccountView.dataLen feed
  let fData := AccountView.dataPtr feed
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    if dLen < OracleAdapter.PythOff.minSize then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_PYTH_V2 then return 1
    if !(← pubkeyEq (fData + OracleAdapter.PythOff.feedId) (e + EntOff.feedId)) then return 1
    return 0
  else if ftype == OracleAdapter.FEED_CHAINLINK then
    if dLen < OracleAdapter.ChainlinkOff.headerTotal then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_CHAINLINK then return 1
    if !(← pubkeyEq (fData + CL_OWNER) (e + EntOff.ctl1)) then return 1
    if !(← pubkeyEq (fData + CL_WRITER) (e + EntOff.ctl2)) then return 1
    return 0
  else
    if dLen < OracleAdapter.SwitchboardOff.minSize then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_SWITCHBOARD then return 1
    if !(← pubkeyEq (fData + SB_AUTHORITY) (e + EntOff.ctl1)) then return 1
    if !(← pubkeyEq (fData + SB_FEEDHASH) (e + EntOff.ctl2)) then return 1
    return 0

@[noinline] def legState (g : Ptr) (idx : UInt64) (legKey legOwner : Ptr) (ftype : UInt8) (fidPtr : Ptr) (feed : AccountView) :
    SolanaM UInt64 := do
  SolanaM.require (idx < (← loadU64 g RegOff.count)) LErr.feedNotRegistered
  let e := g + RegOff.entries + idx * EntOff.size
  requireKeyEq (e + EntOff.feedAccount) legKey LErr.feedNotRegistered
  requireKeyEq (e + EntOff.feedOwner) legOwner LErr.feedNotRegistered
  SolanaM.require ((← loadU8 e EntOff.feedType) == ftype) LErr.feedNotRegistered
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    requireKeyEq (e + EntOff.feedId) fidPtr LErr.feedNotRegistered
  requireKeyEq (AccountView.keyPtr feed) legKey LErr.feedNotRegistered
  if (← loadU8 e EntOff.status) != 1 then return 1
  ctlState feed ftype e

def checkCoreDex (dex percProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic

def checkCoreMarket (mkt percProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic

def checkDestTok (tokAcc tokProg mint : AccountView) (ownerKeyPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tokAcc) (AccountView.keyPtr tokProg)) LErr.badDestination
  SolanaM.require ((← AccountView.dataLen tokAcc) >= 165) LErr.badDestination
  let tData := AccountView.dataPtr tokAcc
  SolanaM.require (← pubkeyEq tData (AccountView.keyPtr mint)) LErr.badDestination
  SolanaM.require (← pubkeyEq (tData + 32) ownerKeyPtr) LErr.badDestination
  SolanaM.require ((← loadU8 tData 108) == 1) LErr.badDestination

@[noinline] def vaultState (cData : Ptr) (pv lpPfl : AccountView) (recPfl : Ptr) : SolanaM UInt64 := do
  requireKeyEq (AccountView.keyPtr lpPfl) recPfl LErr.badVault
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pv) (cData + CfgOff.vaultProg)) LErr.badVault
  SolanaM.require ((← AccountView.dataLen pv) == PercolatorVault.PvOff.size) LErr.badVault
  let vData := AccountView.dataPtr pv
  SolanaM.require ((← loadU32 vData PercolatorVault.PvOff.magic) == PercolatorVault.MAGIC_PVAULT) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) recPfl LErr.badVault
  let ts ← loadU64 vData PercolatorVault.PvOff.totalShares
  return (if ts >= PercolatorVault.DEAD_PV_SHARES + LP_MIN_LIVE_SHARES then 2 else 1)

@[noinline] def cpiCreateMarket (percProg dex mkt mint oracleAuth splitPda : AccountView)
    (ixPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 520
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 IxOp.createMarket
  storeU64 data 1  (← loadU64 ixPtr LaunchIx.initPrice)
  storeU64 data 9  (← loadU64 ixPtr LaunchIx.imBps)
  storeU64 data 17 (← loadU64 ixPtr LaunchIx.mmBps)
  storeU64 data 25 (← loadU64 ixPtr LaunchIx.liqFeeBps)
  storeU64 data 33 (← loadU64 ixPtr LaunchIx.tradeFeeBps)
  storeU64 data 41 (← loadU64 ixPtr LaunchIx.maxMoveBps)
  storeU64 data 49 (← loadU64 ixPtr LaunchIx.maxOi)
  storeU64 data 57 0
  storeU64 data 65 (← loadU64 ixPtr LaunchIx.maxStaleness)
  storeU64 data 73 (← loadU64 ixPtr LaunchIx.minMm)
  pubkeyCopy (data + 81) (AccountView.keyPtr splitPda)
  storeU64 data 113 (← loadU64 ixPtr LaunchIx.fundingCfg)
  storeU16 data 121 0
  pubkeyCopy (data + 123) (ixPtr + LaunchIx.insuranceAuth)
  pubkeyCopy (data + 155) (ixPtr + LaunchIx.bufferAuth)
  writeMeta metas        dex        1 0
  writeMeta (metas + 16) mkt        1 0
  writeMeta (metas + 32) mint       0 0
  writeMeta (metas + 48) oracleAuth 0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) mint
  writeAccountInfo (infos + 168) oracleAuth
  writeInstruction buf (AccountView.keyPtr percProg) metas 4 data 187
  let rc ← sysInvokeSignedC buf infos 4 0 0
  SolanaM.require (rc == 0) rc

@[noinline] def cpiClaimReward (percProg dex mkt splitPda mint dexVault destTok tokProg : AccountView)
    (amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.claimReward
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) mint     0 0
  writeMeta (metas + 64) dexVault 1 0
  writeMeta (metas + 80) destTok  1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) mint
  writeAccountInfo (infos + 224) dexVault
  writeAccountInfo (infos + 280) destTok
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

@[noinline] def cpiDepositBuffer (percProg dex mkt splitPda bufTok mint dexVault tokProg : AccountView)
    (amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.depositBuffer
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) bufTok   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) bufTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

@[noinline] def cpiDepositCollateral (percProg dex pfl splitPda srcTok mint dexVault tokProg : AccountView)
    (amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.depositCollateral
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) pfl      1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) srcTok   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) srcTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

@[noinline] def cpiRecordLaunch (gateProg gateCfg permit splitPda mrec mkt : AccountView)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 496
  let metas := buf + 40
  let infos := buf + 120
  let data  := buf + 400
  let sbuf  := buf + 408
  storeU8 data 0 6
  writeMeta metas        gateCfg  0 0
  writeMeta (metas + 16) permit   1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) mrec     0 0
  writeMeta (metas + 64) mkt      0 0
  writeAccountInfo infos         gateCfg
  writeAccountInfo (infos + 56)  permit
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) mrec
  writeAccountInfo (infos + 224) mkt
  writeInstruction buf (AccountView.keyPtr gateProg) metas 5 data 1
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 5 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ## Instructions -/
/-- #392 (a record written or bound from an account with 0 lamports is deleted by the runtime at the end of the
    transaction, while its effect stays): a caller-supplied record must hold lamports before any store or bind.
    `lamports > 0` is enough, the runtime refuses a data account below the rent-exempt minimum. -/
def requireFunded (a : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports a) != 0) Err.accountNotRentExempt

/-- Op 0 (`InitLauncher`). -/
def handleInitLauncher (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 264) Err.invalidInstructionData
  let percProg      ← AccountView.nextCursor cfg
  let dex           ← AccountView.nextCursor percProg
  let protocolOwner ← AccountView.nextCursor dex
  let imProg        ← AccountView.nextCursor protocolOwner
  let oaProg        ← AccountView.nextCursor imProg
  let pvProg        ← AccountView.nextCursor oaProg
  let launcherProg  ← AccountView.nextCursor pvProg
  let programData   ← AccountView.nextCursor launcherProg
  let authority     ← AccountView.nextCursor programData
  let registry      ← AccountView.nextCursor authority
  requireNonDup cfg; requireNonDup percProg; requireNonDup dex; requireNonDup protocolOwner
  requireNonDup imProg; requireNonDup oaProg; requireNonDup pvProg
  requireNonDup launcherProg; requireNonDup programData; requireNonDup authority; requireNonDup registry
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  requireFunded cfg
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner registry) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable registry) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr registry) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen registry) == RegOff.size) Err.invalidAccountData
  requireFunded registry
  SolanaM.require ((← loadU32 (AccountView.dataPtr registry) 0) == 0) Err.accountAlreadyInitialized
  requireUpgradeAuthority launcherProg programData authority progId
  checkCoreDex dex percProg
  SolanaM.require (← AccountView.isExecutable percProg) LErr.badParams
  SolanaM.require (← AccountView.isExecutable imProg) LErr.badParams
  SolanaM.require (← AccountView.isExecutable oaProg) LErr.badParams
  SolanaM.require (← AccountView.isExecutable pvProg) LErr.badParams
  SolanaM.require (!(← keyIsZero (AccountView.keyPtr protocolOwner))) LErr.badParams
  let protocolBps    ← loadU64 ix.ptr 8
  let bufferBps      ← loadU64 ix.ptr 16
  let minTradeFeeBps ← loadU64 ix.ptr 24
  let bufCooldown    ← loadU64 ix.ptr 32
  let bufDelay       ← loadU64 ix.ptr 40
  let lpBps          ← loadU64 ix.ptr 176
  let minLpLockup    ← loadU64 ix.ptr 216
  let lpDripSlots    ← loadU64 ix.ptr 224
  SolanaM.require (protocolBps <= BPS_DEN && bufferBps <= BPS_DEN - protocolBps &&
                   lpBps <= BPS_DEN - protocolBps - bufferBps) LErr.badParams
  SolanaM.require (minTradeFeeBps >= 1 && minTradeFeeBps <= 1000) LErr.badParams
  SolanaM.require (bufCooldown <= InsuranceModule.MAX_COOLDOWN_SLOTS &&
                   bufDelay <= InsuranceModule.MAX_WITHDRAW_DELAY_SLOTS) LErr.badParams
  SolanaM.require (minLpLockup >= LP_LOCKUP_FLOOR && minLpLockup <= PercolatorVault.MAX_PV_LOCKUP) LErr.badParams
  SolanaM.require (lpDripSlots >= LP_DRIP_MIN_STEPS * minLpLockup && lpDripSlots <= LP_DRIP_MAX) LErr.badParams
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_LCFG
  storeU8  cData CfgOff.version LAUNCHER_VERSION
  pubkeyCopy (cData + CfgOff.percProg)          (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)               (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.quoteMint)         (AccountView.dataPtr dex + DexOff.quoteMint)
  pubkeyCopy (cData + CfgOff.protocolOwner)     (AccountView.keyPtr protocolOwner)
  pubkeyCopy (cData + CfgOff.insModuleProg)     (AccountView.keyPtr imProg)
  pubkeyCopy (cData + CfgOff.oracleAdapterProg) (AccountView.keyPtr oaProg)
  storeU64 cData CfgOff.protocolBps protocolBps
  storeU64 cData CfgOff.bufferBps bufferBps
  storeU64 cData CfgOff.minTradeFeeBps minTradeFeeBps
  storeU64 cData CfgOff.bufCooldown bufCooldown
  storeU64 cData CfgOff.bufDelay bufDelay
  pubkeyCopy (cData + CfgOff.feedOwner0) (ix.ptr + 48)
  pubkeyCopy (cData + CfgOff.feedOwner1) (ix.ptr + 80)
  pubkeyCopy (cData + CfgOff.feedOwner2) (ix.ptr + 112)
  pubkeyCopy (cData + CfgOff.betaGateProg) (ix.ptr + 144)
  pubkeyCopy (cData + CfgOff.vaultProg) (AccountView.keyPtr pvProg)
  storeU64 cData CfgOff.lpBps lpBps
  pubkeyCopy (cData + CfgOff.feedRelayProg) (ix.ptr + 184)
  storeU64 cData CfgOff.minLpLockup minLpLockup
  storeU64 cData CfgOff.lpDripSlots lpDripSlots
  pubkeyCopy (cData + CfgOff.pythPushProg) (ix.ptr + 232)
  pubkeyCopy (cData + CfgOff.feedRegistry) (AccountView.keyPtr registry)
  let g := AccountView.dataPtr registry
  zeroWords g 0 (RegOff.entries >>> 3)
  storeU32 g RegOff.magic MAGIC_LREG
  storeU8  g RegOff.version LAUNCHER_VERSION
  pubkeyCopy (g + RegOff.cfg) (AccountView.keyPtr cfg)

/-- Op 1 (`LaunchMarket`). -/
def handleLaunchMarket (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 9 && ix.len >= LaunchIx.size) Err.invalidInstructionData
  let mrec        ← AccountView.nextCursor cfg
  let creator    ← AccountView.nextCursor mrec
  let percProg   ← AccountView.nextCursor creator
  let dex        ← AccountView.nextCursor percProg
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let oracleAuth ← AccountView.nextCursor mint
  let splitPda   ← AccountView.nextCursor oracleAuth
  requireNonDup cfg; requireNonDup mrec; requireNonDup creator; requireNonDup percProg
  requireNonDup dex; requireNonDup mkt; requireNonDup mint; requireNonDup oracleAuth
  requireNonDup splitPda
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  SolanaM.require (← AccountView.isSigner mrec) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mrec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mrec) == RecOff.size) Err.invalidAccountData
  requireFunded mrec
  SolanaM.require ((← loadU32 (AccountView.dataPtr mrec) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature

  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) LErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) LErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) LErr.mintMismatch
  checkCoreDex dex percProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  requireFunded mkt

  let bump ← loadU8 ix.ptr LaunchIx.bump
  verifySplitPda mrec splitPda bump progId
  let tradeFeeBps ← loadU64 ix.ptr LaunchIx.tradeFeeBps
  SolanaM.require (tradeFeeBps >= (← loadU64 cData CfgOff.minTradeFeeBps)) LErr.feeTooLow
  SolanaM.require (← keyIsZero (ix.ptr + LaunchIx.insuranceAuth)) LErr.badInsuranceAuth
  verifyBufPoolPda (AccountView.keyPtr mkt) (← loadU64 cData CfgOff.bufCooldown)
    (← loadU64 cData CfgOff.bufDelay) (← loadU8 ix.ptr LaunchIx.bufBump)
    (cData + CfgOff.insModuleProg) (ix.ptr + LaunchIx.bufferAuth)
  let oClass ← loadU8 ix.ptr LaunchIx.oracleClass
  let oBump  ← loadU8 ix.ptr LaunchIx.oracleBump
  SolanaM.require (!(← keyIsZero (ix.ptr + LaunchIx.oracleCfg))) LErr.badAdapter
  SolanaM.require (launchStaleOkU oClass (← loadU64 ix.ptr LaunchIx.maxStaleness)) LErr.markTerms
  if oClass == 0 then
    verifyCanonicalPda2 OracleAdapter.TAG_ORAC_AUTH (ix.ptr + LaunchIx.oracleCfg) oBump
      (cData + CfgOff.oracleAdapterProg) (AccountView.keyPtr oracleAuth) LErr.badAdapter
  else
    SolanaM.require (oClass == 1) LErr.badAdapter
    SolanaM.require (!(← keyIsZero (cData + CfgOff.feedRelayProg))) LErr.badAdapter
    verifyCanonicalPda2 FeedRelay.TAG_FRLY (ix.ptr + LaunchIx.oracleCfg) oBump
      (cData + CfgOff.feedRelayProg) (AccountView.keyPtr oracleAuth) LErr.badAdapter

  cpiCreateMarket percProg dex mkt mint oracleAuth splitPda ix.ptr

  checkCoreMarket mkt percProg
  let mData := AccountView.dataPtr mkt
  requireKeyEq (mData + MktOff.dex) (AccountView.keyPtr dex) LErr.birthMismatch
  requireKeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr splitPda) LErr.birthMismatch
  SolanaM.require ((← loadU16 mData MktOff.maxFrontBps) == 0) LErr.birthMismatch
  SolanaM.require ((← loadU64 mData MktOff.tradeFeeBps) == tradeFeeBps) LErr.birthMismatch
  requireKeyEq (mData + MktOff.bufferAuth) (ix.ptr + LaunchIx.bufferAuth) LErr.birthMismatch
  SolanaM.require (← keyIsZero (mData + MktOff.insuranceAuth)) LErr.birthMismatch
  let marketId ← loadU64 mData MktOff.marketId

  let protocolBps ← loadU64 cData CfgOff.protocolBps
  let rData := AccountView.dataPtr mrec
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_LREC
  storeU8  rData RecOff.splitBump bump
  pubkeyCopy (rData + RecOff.cfg)     (AccountView.keyPtr cfg)
  pubkeyCopy (rData + RecOff.market)  (AccountView.keyPtr mkt)
  pubkeyCopy (rData + RecOff.creator) (AccountView.keyPtr creator)
  storeU64 rData RecOff.marketId marketId
  storeU64 rData RecOff.protocolBps protocolBps
  storeU64 rData RecOff.launchSlot (← getSlot)
  storeU64 rData RecOff.tradeFeeBps tradeFeeBps
  storeU64 rData RecOff.bufferBps (← loadU64 cData CfgOff.bufferBps)
  storeU64 rData RecOff.lpBps (← loadU64 cData CfgOff.lpBps)
  storeU8  rData RecOff.oracleClass oClass
  pubkeyCopy (rData + RecOff.adapterCfg) (ix.ptr + LaunchIx.oracleCfg)
  if !(← keyIsZero (cData + CfgOff.betaGateProg)) then
    SolanaM.require (n >= 12) Err.notEnoughAccountKeys
    let gateProg ← AccountView.nextCursor splitPda
    let gateCfg  ← AccountView.nextCursor gateProg
    let permit   ← AccountView.nextCursor gateCfg
    requireNonDup gateProg; requireNonDup gateCfg; requireNonDup permit
    requireKeyEq (AccountView.keyPtr gateCfg) (cData + CfgOff.betaGateProg) LErr.gateMismatch
    requireKeyEq (AccountView.keyPtr gateProg) (AccountView.ownerPtr gateCfg) LErr.gateMismatch
    cpiRecordLaunch gateProg gateCfg permit splitPda mrec mkt (AccountView.keyPtr mrec) bump
  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.marketCount) 1
  storeU64 cData CfgOff.marketCount cnt
  log64 EVT_LAUNCH marketId protocolBps tradeFeeBps cnt

/-- Op 2 (`Distribute`). -/
def handleDistribute (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 14) Err.notEnoughAccountKeys
  let mrec        ← AccountView.nextCursor cfg
  let percProg    ← AccountView.nextCursor mrec
  let dex         ← AccountView.nextCursor percProg
  let mkt         ← AccountView.nextCursor dex
  let splitPda    ← AccountView.nextCursor mkt
  let mint        ← AccountView.nextCursor splitPda
  let dexVault    ← AccountView.nextCursor mint
  let protocolTok ← AccountView.nextCursor dexVault
  let creatorTok  ← AccountView.nextCursor protocolTok
  let tokProg     ← AccountView.nextCursor creatorTok
  let bufTok      ← AccountView.nextCursor tokProg
  let lpPfl       ← AccountView.nextCursor bufTok
  let pvVault     ← AccountView.nextCursor lpPfl
  requireNonDup cfg; requireNonDup mrec; requireNonDup percProg; requireNonDup dex
  requireNonDup mkt; requireNonDup splitPda; requireNonDup mint; requireNonDup dexVault
  requireNonDup protocolTok; requireNonDup creatorTok; requireNonDup tokProg; requireNonDup bufTok
  requireNonDup lpPfl; requireNonDup pvVault
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) LErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) LErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) LErr.mintMismatch
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  checkCoreMarket mkt percProg
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU64 mData MktOff.marketId) == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch
  requireKeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr splitPda) LErr.badSplitPda
  SolanaM.require (!(← AccountView.isSigner splitPda)) LErr.badSplitPda
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  checkDestTok protocolTok tokProg mint (cData + CfgOff.protocolOwner)
  checkDestTok creatorTok tokProg mint (rData + RecOff.creator)
  checkDestTok bufTok tokProg mint (AccountView.keyPtr splitPda)

  let total ← loadU64 mData MktOff.rewardAccrued
  let held  ← loadU64 rData RecOff.heldLp
  let a ← checkedSub64 total held
  let pb ← loadU64 rData RecOff.protocolBps
  let bb ← loadU64 rData RecOff.bufferBps
  let lb ← loadU64 rData RecOff.lpBps
  SolanaM.require (pb <= BPS_DEN && bb <= BPS_DEN && lb <= BPS_DEN && pb + bb + lb <= BPS_DEN) LErr.badParams
  let st ← loadU8 mData MktOff.status
  let bufOk := st == STATUS_ACTIVE || st == STATUS_WINDDOWN
  let bound := !(← keyIsZero (rData + RecOff.lpPortfolio))
  let vs ← if bound then vaultState cData pvVault lpPfl (rData + RecOff.lpPortfolio) else pure 0
  let toProto := !bufOk && vs != 2
  let lpOk := vs == 2
  let w ← loadU64 cData CfgOff.lpDripSlots
  SolanaM.require (w > 0 && w <= LP_DRIP_MAX) LErr.badParams
  let cap ← loadU64 cData CfgOff.minLpLockup
  let now ← getSlot
  let last ← loadU64 rData RecOff.lastLpSlot
  let dt := if now > last then now - last else 0
  let dtw := if dt < w then dt else w
  let num := if dtw < cap then dtw else cap
  let pAmt := planProtocol a pb bb bufOk
  let bAmt := planBuffer a bb bufOk
  let lAmt := planLpPay a held lb toProto lpOk num w
  let xAmt := planLpProto a held lb toProto
  let cAmt := planCreator a pb bb lb
  let heldNew := planHeld a held lb toProto lpOk num w
  SolanaM.require (a > 0 || lAmt > 0 || xAmt > 0 || vs == 1) LErr.nothingAccrued
  let bump ← loadU8 rData RecOff.splitBump
  let protoAmt ← checkedAdd64 pAmt xAmt
  if protoAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg protoAmt
      (AccountView.keyPtr mrec) bump
  if bAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg bAmt
      (AccountView.keyPtr mrec) bump
    cpiDepositBuffer percProg dex mkt splitPda bufTok mint dexVault tokProg bAmt
      (AccountView.keyPtr mrec) bump
  if lAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg lAmt
      (AccountView.keyPtr mrec) bump
    cpiDepositCollateral percProg dex lpPfl splitPda bufTok mint dexVault tokProg lAmt
      (AccountView.keyPtr mrec) bump
  if cAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault creatorTok tokProg cAmt
      (AccountView.keyPtr mrec) bump
  SolanaM.require ((← loadU64 mData MktOff.rewardAccrued) == heldNew) LErr.birthMismatch
  if lAmt > 0 || vs == 1 then
    storeU64 rData RecOff.lastLpSlot now

  storeU64 rData RecOff.heldLp heldNew
  storeU64 rData RecOff.cumProtocol (← checkedAdd64 (← loadU64 rData RecOff.cumProtocol) protoAmt)
  storeU64 rData RecOff.cumBuffer   (← checkedAdd64 (← loadU64 rData RecOff.cumBuffer) bAmt)
  storeU64 rData RecOff.cumLp       (← checkedAdd64 (← loadU64 rData RecOff.cumLp) lAmt)
  storeU64 rData RecOff.cumCreator  (← checkedAdd64 (← loadU64 rData RecOff.cumCreator) cAmt)
  let nd ← checkedAdd64 (← loadU64 rData RecOff.distributions) 1
  storeU64 rData RecOff.distributions nd
  log64 EVT_DISTRIBUTE pAmt bAmt cAmt nd
  log64 EVT_LP_SHARE lAmt heldNew xAmt nd

@[noinline] def requireAllowedOwner (cData keyPtr : Ptr) : SolanaM Unit := do
  let ok0 ← allowEntry cData CfgOff.feedOwner0 keyPtr
  let ok1 ← allowEntry cData CfgOff.feedOwner1 keyPtr
  let ok2 ← allowEntry cData CfgOff.feedOwner2 keyPtr
  SolanaM.require (ok0 || ok1 || ok2) LErr.feedNotAllowed

@[noinline] def checkOracleLeg (cData g : Ptr) (idx : UInt64) (ftype : UInt8) (keyPtr ownerPtr fidPtr : Ptr) (pinned : Bool)
    (feed : AccountView) : SolanaM Unit := do
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2 || ftype == OracleAdapter.FEED_CHAINLINK ||
                   ftype == OracleAdapter.FEED_SWITCHBOARD) LErr.feedNotAllowed
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  requireAllowedOwner cData ownerPtr
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    SolanaM.require (pinned && !(← keyIsZero fidPtr)) LErr.feedNotPinned
  SolanaM.require ((← legState g idx keyPtr ownerPtr ftype fidPtr feed) == 0) LErr.feedNotRegistered

@[noinline] def checkMarkSynced (mData : Ptr) (spot ewma rawBase curSlot lim : UInt64) : SolanaM Unit := do
  let mv ← loadU64 mData MktOff.maxMoveBps
  let p ← loadU64 mData MktOff.markPrice
  SolanaM.require (p <= MAX_PRICE && spot <= MAX_PRICE && mv <= CANON_MAX_MOVE_BPS) LErr.markOffFeed
  SolanaM.require (withinStepU p spot mv) LErr.markOffFeed
  SolanaM.require (headroomU p mv && headroomU spot mv) LErr.markResolution
  SolanaM.require (p <= CANON_MAX_MARK && spot <= CANON_MAX_MARK) LErr.markHeadroom
  SolanaM.require (markAgeU curSlot (← loadU64 mData MktOff.lastOracleSlot) <= lim) LErr.markStale
  if ewma != 0 then
    SolanaM.require (ewma == rawBase) LErr.markOffFeed

@[noinline] def parseFeedInto (out : Ptr) (feed : AccountView) (keyPtr ownerPtr fidPtr : Ptr) (ftype : UInt8) (pinned allowStale : Bool)
    (maxAge curSlot curTs : UInt64) : SolanaM Unit := do
  let (p, c) ← OracleAdapter.parseOracleFeed feed keyPtr ownerPtr fidPtr ftype pinned allowStale maxAge curSlot curTs
  storeU64 out 0 p; storeU64 out 8 c

@[noinline] def legSpot (feed : AccountView) (keyPtr ownerPtr fidPtr : Ptr) (ftype : UInt8) (pinned : Bool)
    (maxAge maxConfBps curSlot curTs : UInt64) : SolanaM (UInt64 × UInt64) := do
  let pc ← stackAlloc 16
  parseFeedInto pc feed keyPtr ownerPtr fidPtr ftype pinned false maxAge curSlot curTs
  let p ← loadU64 pc 0; let c ← loadU64 pc 8
  SolanaM.require (c <= (← mulDiv64 p maxConfBps BPS_DEN)) LErr.markOffFeed
  return (p, c)

@[noinline] def checkMarkTerms (mData : Ptr) : SolanaM Unit := do
  let ms ← loadU64 mData MktOff.maxStaleness
  SolanaM.require (ms >= CANON_MIN_STALENESS && ms <= CANON_MAX_STALENESS) LErr.markTerms
  let mv ← loadU64 mData MktOff.maxMoveBps
  SolanaM.require (mv >= CANON_MIN_MOVE_BPS && mv <= CANON_MAX_MOVE_BPS) LErr.markTerms
  let fc ← loadU64 mData MktOff.fundingCfg
  SolanaM.require (((fc >>> 32) &&& 0xFFFF) <= CANON_MAX_FUND_8H_BPS) LErr.markTerms

def canonMaxAge (anyPyth : Bool) : UInt64 := if anyPyth then CANON_MAX_AGE_SECS else CANON_MAX_AGE_SLOTS

def requireEwmaTerms (alpha maxDev mv : UInt64) : SolanaM Unit := do
  SolanaM.require (mv <= CANON_MAX_MOVE_BPS && ewmaTermsU alpha maxDev mv) LErr.oracleTerms

@[noinline] def adapterSpotInto (out : Ptr) (aData : Ptr) (bFeed qFeed : AccountView) : SolanaM Unit := do
  let clk ← stackAlloc 40; clockInto clk
  let curSlot ← loadU64 clk 0; let curTs ← loadU64 clk 32
  let flags ← loadU8 aData OracleAdapter.AdpOff.flags
  let hasQuote := (flags &&& OracleAdapter.FLAG_HAS_QUOTE) != 0
  let bType ← loadU8 aData OracleAdapter.AdpOff.feedType
  let qType ← loadU8 aData OracleAdapter.AdpOff.quoteFeedType
  let maxAge ← loadU64 aData OracleAdapter.AdpOff.maxFeedAge
  let maxConf ← loadU64 aData OracleAdapter.AdpOff.maxConfBps
  let (baseP, _) ← legSpot bFeed (aData + OracleAdapter.AdpOff.feedAccount) (aData + OracleAdapter.AdpOff.feedOwner)
    (aData + OracleAdapter.AdpOff.feedId) bType ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0) maxAge maxConf curSlot curTs
  let spot ← if hasQuote then do
      let (qP, _) ← legSpot qFeed (aData + OracleAdapter.AdpOff.quoteFeed) (aData + OracleAdapter.AdpOff.quoteFeedOwner)
        (aData + OracleAdapter.AdpOff.quoteFeedId) qType ((flags &&& OracleAdapter.FLAG_PIN_QFID) != 0) maxAge maxConf curSlot curTs
      let r ← mulDiv64 baseP POS_SCALE qP
      SolanaM.require (r > 0 && r <= MAX_PRICE) LErr.markOffFeed
      pure r
    else pure baseP
  storeU64 out 0 spot; storeU64 out 8 baseP

@[noinline] def relaySpot (rData : Ptr) (src : AccountView) : SolanaM UInt64 := do
  let clk ← stackAlloc 40; clockInto clk
  let curSlot ← loadU64 clk 0; let curTs ← loadU64 clk 32
  let (spot, _) ← legSpot src (rData + FeedRelay.CfgOff.sourceAccount) (rData + FeedRelay.CfgOff.sourceOwner)
    (rData + FeedRelay.CfgOff.sourceFeedId) (← loadU8 rData FeedRelay.CfgOff.sourceType) true
    (← loadU64 rData FeedRelay.CfgOff.maxSourceAge) (← loadU64 rData FeedRelay.CfgOff.maxConfBps) curSlot curTs
  pure spot

/-! ## Oracle reading by class -/
@[noinline] def legReadInto (out : Ptr) (feed : AccountView) (keyPtr ownerPtr fidPtr : Ptr) (ftype : UInt8) (pinned : Bool)
    (maxAge maxConfBps curSlot curTs : UInt64) : SolanaM Unit := do
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  SolanaM.require (← pubkeyEq (AccountView.keyPtr feed) keyPtr) OracleAdapter.OErr.feedMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) ownerPtr) Err.illegalOwner
  let fData := AccountView.dataPtr feed
  SolanaM.require ((← AccountView.dataLen feed) >= OracleAdapter.PythOff.minSize) Err.accountDataTooSmall
  SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_PYTH_V2) OracleAdapter.OErr.badFeedFormat
  SolanaM.require ((← loadU8 fData OracleAdapter.PythOff.verLevel) == 1) OracleAdapter.OErr.badFeedFormat
  if pinned then
    SolanaM.require (← pubkeyEq (fData + OracleAdapter.PythOff.feedId) fidPtr) OracleAdapter.OErr.badFeedId
  let pubTime ← loadU64 fData OracleAdapter.PythOff.publishTime
  let (sOk, pg, cg) := pythScaleU (← loadU64 fData OracleAdapter.PythOff.price) (← loadU64 fData OracleAdapter.PythOff.conf)
    (← loadU32 fData OracleAdapter.PythOff.expo)
  let good := sOk && cg <= (← mulDiv64 (if sOk then pg else 0) maxConfBps BPS_DEN)
  let fresh := tolyFreshU curTs pubTime maxAge && (← loadU64 fData OracleAdapter.PythOff.postedSlot) <= curSlot
  storeU8 out 0 (printClassU (pastGraceU curTs pubTime (graceAgeU maxAge)) fresh good)
  storeU64 out 8 (if good then pg else 0)

@[noinline] def adapterReadInto (out : Ptr) (aData : Ptr) (bFeed qFeed : AccountView) : SolanaM Unit := do
  let clk ← stackAlloc 40; clockInto clk
  let curSlot ← loadU64 clk 0; let curTs ← loadU64 clk 32
  let flags ← loadU8 aData OracleAdapter.AdpOff.flags
  let bType ← loadU8 aData OracleAdapter.AdpOff.feedType
  let qType ← loadU8 aData OracleAdapter.AdpOff.quoteFeedType
  let maxAge ← loadU64 aData OracleAdapter.AdpOff.maxFeedAge
  let maxConf ← loadU64 aData OracleAdapter.AdpOff.maxConfBps
  let lb ← stackAlloc 16
  legReadInto lb bFeed (aData + OracleAdapter.AdpOff.feedAccount) (aData + OracleAdapter.AdpOff.feedOwner)
    (aData + OracleAdapter.AdpOff.feedId) bType ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0) maxAge maxConf curSlot curTs
  let kb ← loadU8 lb 0; let baseP ← loadU64 lb 8
  if (flags &&& OracleAdapter.FLAG_HAS_QUOTE) == 0 then
    storeU8 out 0 kb; storeU64 out 8 baseP; return
  let lq ← stackAlloc 16
  legReadInto lq qFeed (aData + OracleAdapter.AdpOff.quoteFeed) (aData + OracleAdapter.AdpOff.quoteFeedOwner)
    (aData + OracleAdapter.AdpOff.quoteFeedId) qType ((flags &&& OracleAdapter.FLAG_PIN_QFID) != 0) maxAge maxConf curSlot curTs
  let kq ← loadU8 lq 0; let qP ← loadU64 lq 8
  let k := worstU kb kq
  if k != READ_OK then
    storeU8 out 0 k; storeU64 out 8 0; return
  let r ← mulDiv64 baseP POS_SCALE qP
  if r == 0 || r > MAX_PRICE then
    storeU8 out 0 READ_GAP; storeU64 out 8 0; return
  storeU8 out 0 READ_OK; storeU64 out 8 r

@[noinline] def relayReadInto (out : Ptr) (rData : Ptr) (src : AccountView) : SolanaM Unit := do
  if (← loadU8 rData FeedRelay.CfgOff.halt) != 0 then
    storeU8 out 0 READ_UNREADABLE; storeU64 out 8 0; return
  let clk ← stackAlloc 40; clockInto clk
  let curSlot ← loadU64 clk 0; let curTs ← loadU64 clk 32
  legReadInto out src (rData + FeedRelay.CfgOff.sourceAccount) (rData + FeedRelay.CfgOff.sourceOwner)
    (rData + FeedRelay.CfgOff.sourceFeedId) (← loadU8 rData FeedRelay.CfgOff.sourceType) true
    (← loadU64 rData FeedRelay.CfgOff.maxSourceAge) (← loadU64 rData FeedRelay.CfgOff.maxConfBps) curSlot curTs

@[noinline] def adapterClassReadInto (out : Ptr) (cData : Ptr) (oc f0 f1 : AccountView) (hasF1 : Bool) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr oc) (cData + CfgOff.oracleAdapterProg)) LErr.badAdapter
  SolanaM.require ((← AccountView.dataLen oc) >= OracleAdapter.AdpOff.size) LErr.badAdapter
  let ocData := AccountView.dataPtr oc
  SolanaM.require (hasF1 || ((← loadU8 ocData OracleAdapter.AdpOff.flags) &&& OracleAdapter.FLAG_HAS_QUOTE) == 0) Err.notEnoughAccountKeys
  adapterReadInto out ocData f0 f1

@[noinline] def relayClassReadInto (out : Ptr) (cData : Ptr) (oc f0 : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr oc) (cData + CfgOff.feedRelayProg)) LErr.badRelay
  SolanaM.require ((← AccountView.dataLen oc) == FeedRelay.CfgOff.size) LErr.badRelay
  relayReadInto out (AccountView.dataPtr oc) f0

@[noinline] def oracleReadNowInto (out : Ptr) (cData rData : Ptr) (oc f0 f1 : AccountView) (hasF1 : Bool) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr oc) (rData + RecOff.adapterCfg) LErr.badAdapter
  if (← loadU8 rData RecOff.oracleClass) == 1 then relayClassReadInto out cData oc f0
  else adapterClassReadInto out cData oc f0 f1 hasF1

@[noinline] def oracleAuthBound (cData rData mData : Ptr) : SolanaM Bool := do
  let bump ← loadU8 rData RecOff.oracleBump
  if (← loadU8 rData RecOff.oracleClass) == 1 then
    pda3Eq FeedRelay.TAG_FRLY (rData + RecOff.adapterCfg) bump (cData + CfgOff.feedRelayProg) (mData + MktOff.oracleAuth)
  else
    pda3Eq OracleAdapter.TAG_ORAC_AUTH (rData + RecOff.adapterCfg) bump (cData + CfgOff.oracleAdapterProg) (mData + MktOff.oracleAuth)

@[noinline] def instanceBound (cData rData mData : Ptr) : SolanaM Bool := do
  let dx := (if (← pubkeyEq (mData + MktOff.dex) (cData + CfgOff.dex)) then (1 : UInt64) else 0) == 1
  let mi := (← loadU64 mData MktOff.marketId) == (← loadU64 rData RecOff.marketId)
  let oa ← oracleAuthBound cData rData mData
  return identityU true dx mi oa

@[noinline] def marketBound (cData rData : Ptr) (mkt : AccountView) : SolanaM Bool := do
  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return false
  if (← AccountView.dataLen mkt) != MktOff.size then return false
  let mData := AccountView.dataPtr mkt
  if (← loadU32 mData MktOff.magic) != MAGIC_MARKET then return false
  return (if (← instanceBound cData rData mData) then (1 : UInt64) else 0) == 1

@[noinline] def verifiedNow (lProg : Ptr) (lcfg : AccountView) (rData mData : Ptr) (oc f0 f1 : AccountView) (hasF1 : Bool) :
    SolanaM Bool := do
  checkCfg lcfg lProg
  requireKeyEq (rData + RecOff.cfg) (AccountView.keyPtr lcfg) LErr.cfgMismatch
  if !(← instanceBound (AccountView.dataPtr lcfg) rData mData) then return false
  let p ← loadU64 mData MktOff.markPrice
  let age := markAgeU (← getSlot) (← loadU64 mData MktOff.lastOracleSlot)
  let lim := markAgeLimitU (← loadU8 rData RecOff.oracleClass) (← loadU64 mData MktOff.maxStaleness)
  let live := markLiveU (← loadU8 mData MktOff.status) p (← loadU64 mData MktOff.maxMoveBps) age lim
  if !live then return false
  let ob ← stackAlloc 16; oracleReadNowInto ob (AccountView.dataPtr lcfg) rData oc f0 f1 hasF1
  let k ← loadU8 ob 0; let spot ← loadU64 ob 8
  return verifiedRuleU live k p spot

@[noinline] def checkAdapterOracle (cData g : Ptr) (adp mkt : AccountView) (mData : Ptr) (bIdx qIdx : UInt64)
    (bFeed qFeed : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr adp) (cData + CfgOff.oracleAdapterProg)) LErr.badAdapter
  SolanaM.require ((← AccountView.dataLen adp) >= OracleAdapter.AdpOff.size) LErr.badAdapter
  let aData := AccountView.dataPtr adp
  SolanaM.require ((← loadU32 aData OracleAdapter.AdpOff.magic) == OracleAdapter.MAGIC_ADAPTER) LErr.badAdapter
  requireKeyEq (aData + OracleAdapter.AdpOff.market) (AccountView.keyPtr mkt) LErr.badAdapter
  requireKeyEq (aData + OracleAdapter.AdpOff.percProg) (cData + CfgOff.percProg) LErr.badAdapter
  verifyPda3 OracleAdapter.TAG_ORAC_AUTH (AccountView.keyPtr adp)
    (← loadU8 aData OracleAdapter.AdpOff.pdaBump) (cData + CfgOff.oracleAdapterProg)
    (mData + MktOff.oracleAuth) LErr.badAdapter
  let flags ← loadU8 aData OracleAdapter.AdpOff.flags
  let bType ← loadU8 aData OracleAdapter.AdpOff.feedType
  checkOracleLeg cData g bIdx bType (aData + OracleAdapter.AdpOff.feedAccount) (aData + OracleAdapter.AdpOff.feedOwner)
    (aData + OracleAdapter.AdpOff.feedId) ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0) bFeed
  let hasQuote := (flags &&& OracleAdapter.FLAG_HAS_QUOTE) != 0
  let qType ← loadU8 aData OracleAdapter.AdpOff.quoteFeedType
  if hasQuote then
    checkOracleLeg cData g qIdx qType (aData + OracleAdapter.AdpOff.quoteFeed) (aData + OracleAdapter.AdpOff.quoteFeedOwner)
      (aData + OracleAdapter.AdpOff.quoteFeedId) ((flags &&& OracleAdapter.FLAG_PIN_QFID) != 0) qFeed
  let anyPyth := bType == OracleAdapter.FEED_PYTH_V2 || (hasQuote && qType == OracleAdapter.FEED_PYTH_V2)
  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.maxFeedAge) == canonMaxAge anyPyth) LErr.oracleTerms
  let mcb ← loadU64 aData OracleAdapter.AdpOff.maxConfBps
  SolanaM.require (mcb >= CANON_MIN_CONF_BPS && mcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms
  SolanaM.require ((flags &&& OracleAdapter.FLAG_HYBRID_AH) == 0) LErr.oracleTerms
  let alpha ← loadU64 aData OracleAdapter.AdpOff.ewmaAlphaBps
  requireEwmaTerms alpha (← loadU64 aData OracleAdapter.AdpOff.ewmaMaxDevBps) (← loadU64 mData MktOff.maxMoveBps)
  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.fundingBpsPerStep) <= CANON_MAX_FUND_STEP_BPS) LErr.markTerms
  let clk ← stackAlloc 40; clockInto clk
  let curSlot ← loadU64 clk 0
  let sb ← stackAlloc 16; adapterSpotInto sb aData bFeed qFeed
  let spot ← loadU64 sb 0; let baseP ← loadU64 sb 8
  let ewma ← loadU64 aData OracleAdapter.AdpOff.ewmaPrice
  checkMarkSynced mData spot (if alpha > 0 then ewma else 0) baseP curSlot (markAgeLimitU 0 0)

@[noinline] def checkRelayOracle (cData g : Ptr) (relay mkt : AccountView) (mData : Ptr) (marketId sIdx : UInt64)
    (src : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr relay) (cData + CfgOff.feedRelayProg)) LErr.badRelay
  SolanaM.require ((← AccountView.dataLen relay) == FeedRelay.CfgOff.size) LErr.badRelay
  let rData := AccountView.dataPtr relay
  SolanaM.require ((← loadU32 rData FeedRelay.CfgOff.magic) == FeedRelay.MAGIC_FRLY) LErr.badRelay
  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.version) == FeedRelay.RELAY_VERSION) LErr.badRelay
  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.mode) == 1) LErr.badRelay
  requireKeyEq (rData + FeedRelay.CfgOff.market) (AccountView.keyPtr mkt) LErr.badRelay
  SolanaM.require ((← loadU64 rData FeedRelay.CfgOff.marketId) == marketId) LErr.badRelay
  requireKeyEq (rData + FeedRelay.CfgOff.percProg) (cData + CfgOff.percProg) LErr.badRelay
  requireKeyEq (rData + FeedRelay.CfgOff.guardian) (cData + CfgOff.protocolOwner) LErr.badRelay
  verifyPda3 FeedRelay.TAG_FRLY (AccountView.keyPtr relay) (← loadU8 rData FeedRelay.CfgOff.pdaBump)
    (cData + CfgOff.feedRelayProg) (mData + MktOff.oracleAuth) LErr.badRelay
  requireAllowedOwner cData (rData + FeedRelay.CfgOff.sourceOwner)
  let sType ← loadU8 rData FeedRelay.CfgOff.sourceType
  SolanaM.require (sType == OracleAdapter.FEED_PYTH_V2 || sType == OracleAdapter.FEED_SWITCHBOARD) LErr.feedNotAllowed
  SolanaM.require (sType == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  SolanaM.require (!(← keyIsZero (rData + FeedRelay.CfgOff.sourceFeedId))) LErr.feedNotPinned
  SolanaM.require ((← legState g sIdx (rData + FeedRelay.CfgOff.sourceAccount) (rData + FeedRelay.CfgOff.sourceOwner) sType
    (rData + FeedRelay.CfgOff.sourceFeedId) src) == 0) LErr.feedNotRegistered
  let age ← loadU64 rData FeedRelay.CfgOff.maxSourceAge
  SolanaM.require (age == canonMaxAge (sType == OracleAdapter.FEED_PYTH_V2)) LErr.oracleTerms
  let rcb ← loadU64 rData FeedRelay.CfgOff.maxConfBps
  SolanaM.require (rcb >= CANON_MIN_CONF_BPS && rcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms
  requireEwmaTerms (← loadU64 rData FeedRelay.CfgOff.ewmaAlphaBps) (← loadU64 rData FeedRelay.CfgOff.ewmaMaxDevBps)
    (← loadU64 mData MktOff.maxMoveBps)
  let mult ← loadU64 rData FeedRelay.CfgOff.multBps
  SolanaM.require (mult >= CANON_MIN_MULT_BPS && mult <= CANON_MAX_MULT_BPS) LErr.oracleTerms
  let fdt ← loadU64 rData FeedRelay.CfgOff.minFundDt
  SolanaM.require (fdt >= CANON_MIN_FUND_DT && fdt <= CANON_MAX_FUND_DT) LErr.oracleTerms
  SolanaM.require (fdt * 2 <= (← loadU64 mData MktOff.maxStaleness)) LErr.oracleTerms
  let clk ← stackAlloc 40; clockInto clk
  let curSlot ← loadU64 clk 0
  let spot ← relaySpot rData src
  checkMarkSynced mData spot 0 spot curSlot
    (markAgeLimitU 1 (← loadU64 mData MktOff.maxStaleness))

/-- Op 3 (`Activate`). -/
def handleActivate (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 3) Err.notEnoughAccountKeys
  let mrec    ← AccountView.nextCursor cfg
  let mkt     ← AccountView.nextCursor mrec
  let adp     ← AccountView.nextCursor mkt
  let bufPool ← AccountView.nextCursor adp
  let reg     ← AccountView.nextCursor bufPool
  let bFeed   ← AccountView.nextCursor reg
  let qFeed   ← if n >= 8 then AccountView.nextCursor bFeed else pure bFeed
  requireNonDup cfg; requireNonDup mrec; requireNonDup mkt; requireNonDup adp; requireNonDup bufPool
  requireNonDup reg; requireNonDup bFeed; requireNonDup qFeed
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU8 rData RecOff.verified) == 0) LErr.alreadyActive
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let marketId ← loadU64 mData MktOff.marketId
  SolanaM.require (marketId == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) LErr.mktNotActive

  requireKeyEq (AccountView.keyPtr adp) (rData + RecOff.adapterCfg) LErr.badAdapter
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let bIdx := (← loadU8 ix.ptr 1).toUInt64
  let qIdx := (← loadU8 ix.ptr 2).toUInt64
  let isRelay := (← loadU8 rData RecOff.oracleClass) == 1
  checkMarkTerms mData
  SolanaM.require (launchStaleOkU (← loadU8 rData RecOff.oracleClass) (← loadU64 mData MktOff.maxStaleness)) LErr.markTerms
  if isRelay then
    checkRelayOracle cData g adp mkt mData marketId bIdx bFeed
  else
    checkAdapterOracle cData g adp mkt mData bIdx qIdx bFeed qFeed

  requireKeyEq (AccountView.keyPtr bufPool) (mData + MktOff.bufferAuth) LErr.badBufferAuth
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr bufPool) (cData + CfgOff.insModuleProg)) LErr.badBufferAuth
  SolanaM.require ((← AccountView.dataLen bufPool) == InsuranceModule.InsPoolOff.size) LErr.badBufferAuth
  let pData := AccountView.dataPtr bufPool
  SolanaM.require ((← loadU32 pData InsuranceModule.InsPoolOff.magic) == InsuranceModule.MAGIC_INS_POOL) LErr.badBufferAuth
  SolanaM.require ((← loadU8 pData InsuranceModule.InsPoolOff.poolKind) == 1) LErr.badBufferAuth
  requireKeyEq (pData + InsuranceModule.InsPoolOff.market) (AccountView.keyPtr mkt) LErr.badBufferAuth
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.marketId) == marketId) LErr.badBufferAuth

  -- #392: the market, the adapter / relay cfg and the buffer pool must hold lamports before `verified` is set over them
  requireFunded mkt; requireFunded adp; requireFunded bufPool
  storeU8 rData RecOff.oracleBump (← loadU8 (AccountView.dataPtr adp)
    (if isRelay then FeedRelay.CfgOff.pdaBump else OracleAdapter.AdpOff.pdaBump))
  SolanaM.require (← instanceBound cData rData mData) LErr.mktMismatch
  storeU8 rData RecOff.verified (if isRelay then 2 else 1)
  log64 EVT_ACTIVATE marketId 0 0 0

/-- Op 4 (`BindVault`). -/
def handleBindVault (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mrec  ← AccountView.nextCursor cfg
  let mkt   ← AccountView.nextCursor mrec
  let pv    ← AccountView.nextCursor mkt
  let lpPfl ← AccountView.nextCursor pv
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let binder ← AccountView.nextCursor lpPfl
  let seedRec ← AccountView.nextCursor binder
  requireNonDup cfg; requireNonDup mrec; requireNonDup mkt; requireNonDup pv; requireNonDup lpPfl
  requireNonDup binder; requireNonDup seedRec
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  SolanaM.require (← AccountView.isSigner binder) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr binder) (cData + CfgOff.protocolOwner) LErr.notAuthorized
  SolanaM.require (← keyIsZero (rData + RecOff.lpPortfolio)) LErr.vaultAlreadyBound
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let marketId ← loadU64 mData MktOff.marketId
  SolanaM.require (marketId == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pv) (cData + CfgOff.vaultProg)) LErr.badVault
  SolanaM.require ((← AccountView.dataLen pv) == PercolatorVault.PvOff.size) LErr.badVault
  requireFunded pv
  requireFunded lpPfl
  requireFunded seedRec
  let vData := AccountView.dataPtr pv
  SolanaM.require ((← loadU32 vData PercolatorVault.PvOff.magic) == PercolatorVault.MAGIC_PVAULT) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.percProg) (cData + CfgOff.percProg) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.dex) (cData + CfgOff.dex) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) (AccountView.keyPtr lpPfl) LErr.badVault
  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.depositCap) == 0) LErr.badVault
  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.lockupSlots) >= (← loadU64 cData CfgOff.minLpLockup)) LErr.badVault
  let cnt := (← loadU8 vData PercolatorVault.PvOff.allowedCount).toUInt64
  let a := vData + PercolatorVault.PvOff.allowedMarkets
  let h0 ← if cnt > 0 then pure ((← loadU64 a 0)  == marketId) else pure false
  let h1 ← if cnt > 1 then pure ((← loadU64 a 8)  == marketId) else pure false
  let h2 ← if cnt > 2 then pure ((← loadU64 a 16) == marketId) else pure false
  let h3 ← if cnt > 3 then pure ((← loadU64 a 24) == marketId) else pure false
  let h4 ← if cnt > 4 then pure ((← loadU64 a 32) == marketId) else pure false
  let h5 ← if cnt > 5 then pure ((← loadU64 a 40) == marketId) else pure false
  let h6 ← if cnt > 6 then pure ((← loadU64 a 48) == marketId) else pure false
  let h7 ← if cnt > 7 then pure ((← loadU64 a 56) == marketId) else pure false
  SolanaM.require (h0 || h1 || h2 || h3 || h4 || h5 || h6 || h7) LErr.badVault
  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.totalShares) >=
    PercolatorVault.DEAD_PV_SHARES + LP_MIN_LIVE_SHARES) LErr.vaultEmpty
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr seedRec) (cData + CfgOff.vaultProg)) LErr.deadShares
  SolanaM.require ((← AccountView.dataLen seedRec) == PercolatorVault.PvRecOff.size) LErr.deadShares
  let sData := AccountView.dataPtr seedRec
  SolanaM.require ((← loadU32 sData PercolatorVault.PvRecOff.magic) == PercolatorVault.MAGIC_PVREC) LErr.deadShares
  requireKeyEq (sData + PercolatorVault.PvRecOff.vault) (AccountView.keyPtr pv) LErr.deadShares
  let owned ← checkedAdd64 (← loadU64 sData PercolatorVault.PvRecOff.shares) PercolatorVault.DEAD_PV_SHARES
  SolanaM.require (owned == (← loadU64 vData PercolatorVault.PvOff.totalShares)) LErr.deadShares

  pubkeyCopy (rData + RecOff.lpPortfolio) (AccountView.keyPtr lpPfl)
  storeU64 rData RecOff.lastLpSlot (← getSlot)
  log64 EVT_BIND_VAULT marketId 0 0 0

/-- Op 5 (`RegisterFeed`). -/
def handleRegisterFeed (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 5) Err.invalidInstructionData
  let reg   ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor reg
  let feed  ← AccountView.nextCursor owner
  requireNonDup cfg; requireNonDup reg; requireNonDup owner; requireNonDup feed
  SolanaM.require (← AccountView.isWritable reg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner owner) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr owner) (cData + CfgOff.protocolOwner) LErr.notAuthorized
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let count ← loadU64 g RegOff.count
  SolanaM.require (count < REG_MAX) LErr.badRegistry
  regDupLoop g (AccountView.keyPtr feed) count 0
  let ftype ← loadU8 ix.ptr 1
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2 || ftype == OracleAdapter.FEED_CHAINLINK ||
                   ftype == OracleAdapter.FEED_SWITCHBOARD) LErr.feedNotAllowed
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  requireAllowedOwner cData (AccountView.ownerPtr feed)
  let e := g + RegOff.entries + count * EntOff.size
  zeroWords e 0 (EntOff.size >>> 3)
  pubkeyCopy (e + EntOff.feedAccount) (AccountView.keyPtr feed)
  pubkeyCopy (e + EntOff.feedOwner) (AccountView.ownerPtr feed)
  let dLen ← AccountView.dataLen feed
  let fData := AccountView.dataPtr feed
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    SolanaM.require (dLen >= OracleAdapter.PythOff.minSize) LErr.badRegistry
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_PYTH_V2) LErr.badRegistry
    SolanaM.require ((← loadU8 fData OracleAdapter.PythOff.verLevel) == 1) LErr.badRegistry
    let fid := fData + OracleAdapter.PythOff.feedId
    SolanaM.require (!(← keyIsZero fid)) LErr.badRegistry
    SolanaM.require (!(← keyIsZero (cData + CfgOff.pythPushProg))) LErr.notPushFeed
    let shard ← loadU16 ix.ptr 2
    verifyPushPda shard fid (← loadU8 ix.ptr 4) (cData + CfgOff.pythPushProg) (AccountView.keyPtr feed)
    pubkeyCopy (e + EntOff.feedId) fid
    storeU16 e EntOff.shard shard
  else if ftype == OracleAdapter.FEED_CHAINLINK then
    SolanaM.require (dLen >= OracleAdapter.ChainlinkOff.headerTotal + OracleAdapter.ChainlinkOff.entrySize) LErr.badRegistry
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_CHAINLINK) LErr.badRegistry
    SolanaM.require ((← loadU8 fData OracleAdapter.ChainlinkOff.version) == 2) LErr.badRegistry
    pubkeyCopy (e + EntOff.ctl1) (fData + CL_OWNER)
    pubkeyCopy (e + EntOff.ctl2) (fData + CL_WRITER)
  else
    SolanaM.require (dLen >= OracleAdapter.SwitchboardOff.minSize) LErr.badRegistry
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_SWITCHBOARD) LErr.badRegistry
    pubkeyCopy (e + EntOff.ctl1) (fData + SB_AUTHORITY)
    pubkeyCopy (e + EntOff.ctl2) (fData + SB_FEEDHASH)
  storeU8  e EntOff.feedType ftype
  storeU8  e EntOff.status 1
  storeU64 e EntOff.regSlot (← getSlot)
  storeU64 g RegOff.count (count + 1)
  log64 EVT_REGISTER count ftype.toUInt64 0 0

/-- Op 6 (`RetireFeed`). -/
def handleRetireFeed (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 2) Err.invalidInstructionData
  let reg   ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor reg
  requireNonDup cfg; requireNonDup reg; requireNonDup owner
  SolanaM.require (← AccountView.isWritable reg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner owner) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr owner) (cData + CfgOff.protocolOwner) LErr.notAuthorized
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let idx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (idx < (← loadU64 g RegOff.count)) LErr.badRegistry
  let e := g + RegOff.entries + idx * EntOff.size
  SolanaM.require ((← loadU8 e EntOff.status) == 1) LErr.badRegistry
  storeU8 e EntOff.status 2
  log64 EVT_RETIRE idx 0 0 0

/-- Op 7 (`Unverify`). -/
def handleUnverify (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= 3) Err.invalidInstructionData
  let mrec ← AccountView.nextCursor cfg
  let adp  ← AccountView.nextCursor mrec
  let reg  ← AccountView.nextCursor adp
  let f0   ← AccountView.nextCursor reg
  let f1   ← if n >= 6 then AccountView.nextCursor f0 else pure f0
  requireNonDup cfg; requireNonDup mrec; requireNonDup adp; requireNonDup reg; requireNonDup f0; requireNonDup f1
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU8 rData RecOff.verified) != 0) LErr.stillValid
  requireKeyEq (AccountView.keyPtr adp) (rData + RecOff.adapterCfg) LErr.badAdapter
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let i0 := (← loadU8 ix.ptr 1).toUInt64
  let i1 := (← loadU8 ix.ptr 2).toUInt64
  let aData := AccountView.dataPtr adp
  let bad ← if (← loadU8 rData RecOff.oracleClass) == 1 then do
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr adp) (cData + CfgOff.feedRelayProg)) LErr.badRelay
      SolanaM.require ((← AccountView.dataLen adp) == FeedRelay.CfgOff.size) LErr.badRelay
      legState g i0 (aData + FeedRelay.CfgOff.sourceAccount) (aData + FeedRelay.CfgOff.sourceOwner)
        (← loadU8 aData FeedRelay.CfgOff.sourceType) (aData + FeedRelay.CfgOff.sourceFeedId) f0
    else do
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr adp) (cData + CfgOff.oracleAdapterProg)) LErr.badAdapter
      SolanaM.require ((← AccountView.dataLen adp) >= OracleAdapter.AdpOff.size) LErr.badAdapter
      let s0 ← legState g i0 (aData + OracleAdapter.AdpOff.feedAccount) (aData + OracleAdapter.AdpOff.feedOwner)
        (← loadU8 aData OracleAdapter.AdpOff.feedType) (aData + OracleAdapter.AdpOff.feedId) f0
      if s0 != 0 then pure s0
      else if n >= 6 && ((← loadU8 aData OracleAdapter.AdpOff.flags) &&& OracleAdapter.FLAG_HAS_QUOTE) != 0 then
        legState g i1 (aData + OracleAdapter.AdpOff.quoteFeed) (aData + OracleAdapter.AdpOff.quoteFeedOwner)
          (← loadU8 aData OracleAdapter.AdpOff.quoteFeedType) (aData + OracleAdapter.AdpOff.quoteFeedId) f1
      else pure 0
  SolanaM.require (bad != 0) LErr.stillValid
  storeU8 rData RecOff.verified 0
  log64 EVT_UNVERIFY (← loadU64 rData RecOff.marketId) i0 i1 0

/-- Op 9 (`UnverifyMark`). -/
def handleUnverifyMark (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n == 3 || n >= 5) Err.notEnoughAccountKeys
  let mrec ← AccountView.nextCursor cfg
  let mkt  ← AccountView.nextCursor mrec
  let oc   ← if n >= 5 then AccountView.nextCursor mkt else pure mkt
  let f0   ← if n >= 5 then AccountView.nextCursor oc else pure mkt
  let f1   ← if n >= 6 then AccountView.nextCursor f0 else pure f0
  requireNonDup cfg; requireNonDup mrec; requireNonDup mkt
  if n >= 5 then do requireNonDup oc; requireNonDup f0; requireNonDup f1
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU8 rData RecOff.verified) != 0) LErr.stillValid
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  if !(← marketBound cData rData mkt) then
    storeU8 rData RecOff.verified 0
    log64 EVT_UNVERIFY (← loadU64 rData RecOff.marketId) 252 0 0
    return
  let mData := AccountView.dataPtr mkt
  let p  ← loadU64 mData MktOff.markPrice
  let mv ← loadU64 mData MktOff.maxMoveBps
  let st ← loadU8 mData MktOff.status
  let cls ← loadU8 rData RecOff.oracleClass
  let age := markAgeU (← getSlot) (← loadU64 mData MktOff.lastOracleSlot)
  let lim := unverifyAgeLimitU cls (← loadU64 mData MktOff.maxStaleness)
  let live := markLiveU st p mv age lim
  if live && n >= 5 then
    let ob ← stackAlloc 16; oracleReadNowInto ob cData rData oc f0 f1 (n >= 6)
    let k ← loadU8 ob 0; let spot ← loadU64 ob 8
    let d := unverifyDecideU live k p spot
    SolanaM.require (d != UM_KEEP) LErr.stillValid
    storeU8 rData RecOff.verified 0
    log64 EVT_UNVERIFY (← loadU64 rData RecOff.marketId) (if d == UM_STRIP_UNREADABLE then 253 else 254) spot p
  else
    SolanaM.require (!live) LErr.stillValid
    storeU8 rData RecOff.verified 0
    log64 EVT_UNVERIFY (← loadU64 rData RecOff.marketId) 255 st.toUInt64 p

/-- Op 8 (`RefreshFeed`). -/
def handleRefreshFeed (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 3) Err.invalidInstructionData
  let reg   ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor reg
  let feed  ← AccountView.nextCursor owner
  requireNonDup cfg; requireNonDup reg; requireNonDup owner; requireNonDup feed
  SolanaM.require (← AccountView.isWritable reg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner owner) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr owner) (cData + CfgOff.protocolOwner) LErr.notAuthorized
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let idx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (idx < (← loadU64 g RegOff.count)) LErr.badRegistry
  let e := g + RegOff.entries + idx * EntOff.size
  requireKeyEq (AccountView.keyPtr feed) (e + EntOff.feedAccount) LErr.badRegistry
  SolanaM.require ((← loadU8 e EntOff.feedType) == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  requireAllowedOwner cData (AccountView.ownerPtr feed)
  let dLen ← AccountView.dataLen feed
  let fData := AccountView.dataPtr feed
  SolanaM.require (dLen >= OracleAdapter.PythOff.minSize) LErr.badRegistry
  SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_PYTH_V2) LErr.badRegistry
  SolanaM.require ((← loadU8 fData OracleAdapter.PythOff.verLevel) == 1) LErr.badRegistry
  let fid := fData + OracleAdapter.PythOff.feedId
  requireKeyEq fid (e + EntOff.feedId) LErr.badRegistry
  SolanaM.require (!(← keyIsZero (cData + CfgOff.pythPushProg))) LErr.notPushFeed
  verifyPushPda (← loadU16 e EntOff.shard) fid (← loadU8 ix.ptr 2) (cData + CfgOff.pythPushProg) (AccountView.keyPtr feed)
  pubkeyCopy (e + EntOff.feedOwner) (AccountView.ownerPtr feed)
  storeU8  e EntOff.status 1
  storeU64 e EntOff.regSlot (← getSlot)
  log64 EVT_REFRESH idx 0 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitLauncher input
  else if op == 1 then handleLaunchMarket input
  else if op == 2 then handleDistribute input
  else if op == 3 then handleActivate input
  else if op == 4 then handleBindVault input
  else if op == 5 then handleRegisterFeed input
  else if op == 6 then handleRetireFeed input
  else if op == 7 then handleUnverify input
  else if op == 8 then handleRefreshFeed input
  else if op == 9 then handleUnverifyMark input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.Launcher
