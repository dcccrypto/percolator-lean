/-
  Companions.BetaGateVerify: a creator has one permit address at a gate. `GrantPermit` calls `requirePermitPda` before it makes the account; these
  theorems are about that function. That the handler calls it on its own accounts is read in the code and tested (e2e/litesvm/betagate.ts).
  Not part of the ELF (the entrypoint is `Companions.BetaGate.entrypoint`).
-/
import Companions.BetaGate
import Companions.LauncherVerify

namespace Companions.BetaGate.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.FrameAuto Percolator
open Companions.Vendor.PdaBuf
open Companions.BetaGate

/-- The 32 bytes at `p`. -/
abbrev keyAt (s : SvmState) (p : Ptr) : List UInt8 := pubkeyToBytes (readPubkey s p)

/-- What the runtime's PDA search gives for the permit of `creator` at the gate `cfg` of the program `prog`. -/
def permitOf (cfg creator prog : List UInt8) : Option (List UInt8 × UInt8) :=
  tryFindPda (u32ToLeBytes TAG_PERMIT ++ cfg ++ creator) prog

/-- The caller's memory layout: room on the stack, and the four keys in account memory. -/
structure Placed (s : SvmState) (cfg creator prog permit : Ptr) : Prop where
  spLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat
  spHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  spAl : s.stackSp.toNat % 8 = 0
  cfgLo : ACC_MEM_LO.toNat ≤ cfg.toNat
  cfgHi : cfg.toNat + 32 < 2 ^ 64
  creatorLo : ACC_MEM_LO.toNat ≤ creator.toNat
  creatorHi : creator.toNat + 32 < 2 ^ 64
  progLo : ACC_MEM_LO.toNat ≤ prog.toNat
  progHi : prog.toNat + 32 < 2 ^ 64
  permitLo : ACC_MEM_LO.toNat ≤ permit.toNat
  permitHi : permit.toNat + 32 < 2 ^ 64

/-- THEOREM BG1 `permit_address`: when `requirePermitPda` returns, the permit's key and the bump are what the search gives for this gate,
    this creator and this program, and account memory is as it was. -/
theorem permit_address {cfg creator prog permit : Ptr} {bump : UInt8} {s t : SvmState} (hP : Placed s cfg creator prog permit)
    (h : requirePermitPda cfg creator bump prog permit s = .ok () t) :
    permitOf (keyAt s cfg) (keyAt s creator) (keyAt s prog) = some (keyAt s permit, bump) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  unfold requirePermitPda at h
  obtain ⟨buf, sD, hD, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, hFind, hFr⟩ := Launcher.Verify.derivePdaL_ok_inv hP.spLo hP.spHi hP.spAl hP.cfgLo hP.cfgHi (Or.inr hP.creatorLo)
    (by rw [show (32 : UInt64).toNat = 32 from rfl]; exact hP.creatorHi) (by decide) hP.progLo hP.progHi hD
  replace h := SvmPeel.bind_pubkeyEq_ok h
  obtain ⟨hKey, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU8_ok h
  obtain ⟨hBump, ht⟩ := (require_ok_iff _ _ _ _ _).mp h
  have hSM : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hLo := hP.permitLo
  have hSame : readPubkey sD permit = readPubkey s permit :=
    readPubkey_eq_of_mem_agree (by have := hP.permitHi; omega) fun x hx => hFr x (by unfold inSpanNat at hx; omega)
  have hKey' : readPubkey sD (buf + 72) = readPubkey s permit := by rw [← hSame]; simpa using hKey
  have hBump' : sD.readU8 (buf + 4) = bump := by simpa using hBump
  refine ⟨?_, fun x hx => ?_⟩
  · unfold permitOf keyAt
    have e : ∀ (u : SvmState) (p : Ptr), pubkeyToBytes (readPubkey u p) = memReadBytes u.mem p 32 := fun _ _ =>
      (memReadBytes_32_eq_pubkeyToBytes ..).symm
    rw [e s cfg, e s creator, e s prog, ← hKey', ← hBump', e sD (buf + 72), ← s_readBytes_eq sD]
    exact hFind
  · rw [ht]; exact hFr x (by omega)

/-- THEOREM BG2 `one_permit_address`: two calls that return, at any two times and with any bumps, for the same gate, creator and program had
    the same permit key and the same bump. So `GrantPermit`, which calls this check (read and tested, not proved), has no second address
    for a creator at a gate. -/
theorem one_permit_address {cfg creator prog permit cfg' creator' prog' permit' : Ptr} {bump bump' : UInt8} {s t s' t' : SvmState}
    (hP : Placed s cfg creator prog permit) (hP' : Placed s' cfg' creator' prog' permit')
    (h : requirePermitPda cfg creator bump prog permit s = .ok () t) (h' : requirePermitPda cfg' creator' bump' prog' permit' s' = .ok () t')
    (hCfg : keyAt s cfg = keyAt s' cfg') (hCreator : keyAt s creator = keyAt s' creator') (hProg : keyAt s prog = keyAt s' prog') :
    keyAt s permit = keyAt s' permit' ∧ bump = bump' := by
  have a := (permit_address hP h).1
  have b := (permit_address hP' h').1
  rw [hCfg, hCreator, hProg, b] at a
  injection a with a
  injection a with a1 a2
  exact ⟨a1.symm, a2.symm⟩

end Companions.BetaGate.Verify
