import Companions.RiskControllerCapitalV8Refine
open Companions.RiskController Companions.RiskController.CapitalV8 Companions.RiskController.ExitV7b
/-- v8c FUND row calibration on Core's integer rules (SO:211-249), maximum adverse funding: each UpdateOracle comes 1500 slots
    after the last, moves the mark +⌊m·10/1e4⌋ and charges the LP (short 296) funding = the whole budget left:
    min(⌊m·20/1e4⌋ − step, ⌊m·1e5·1500/(1e6·72000)⌋). Start: the lock state (mark 1e8, LP settled E0).
    Row per update n: (n, mark, Kmove = Σ(step+f), Kmove bps of p0, E, alice need (LP leg 298), bo need (300) + alice fee). -/
def upd (m : Nat) : Nat × Nat := let st := m * 10 / 10000; (st, min (m * 20 / 10000 - st) (m * 100000 * 1500 / (1000000 * 72000)))
def walk : Nat → Nat → Nat → Int → List (Nat × Nat × Nat × Nat × Int × Nat × Nat)
  | 0, _, _, _ => []
  | fuel + 1, n, m, e =>
    let (st, f) := upd m
    let m' := m + st; let e' := e - 296 * (st + f); let km := m' - 100000000 + (n + 1) * 0
    let row := (n + 1, m', km, 0, e', handReqN 298000000 2000000 0 0 m' 500 1000000 10, handReqN 300000000 2000000 0 0 m' 500 1000000 10 + mReqN 2000000 m' 10)
    row :: walk fuel (n + 1) m' e'
def kmove : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, m, acc => let (st, f) := upd m; kmove k (m + st) (acc + st + f)
#eval (List.range 12).map (fun i => let n := 90 + i; let r := (walk n 0 100000000 7916000150).getLast!; (n, r.2.1, kmove n 100000000 0, kmove n 100000000 0 * 10000 / 100000000, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2))
