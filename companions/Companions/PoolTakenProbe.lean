import Companions.PoolTaken
/-! Entry points of one handler each, so that a build that is refused says where. Not a program. -/
namespace Companions.PoolTakenProbe
open LeanSVM
open Companions.PoolTaken
def take (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handleTake input) s
def fill (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handleFillTaken input) s
def endt (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handleEndTaken input) s
end Companions.PoolTakenProbe
