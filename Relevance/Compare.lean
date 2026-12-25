import Proof
open ThreadChoice ThreadChoice.Pointwise

/-- AX changes fastest. Scores are the four base-nine digits. -/
def main : IO Unit := do
  for seed in [0:6561] do
    let s : Score := fun i => ((seed / 9^i % 9 : Nat) : Rat)
    let encode := fun (l : List Nat) => String.join (l.map toString)
    IO.println (encode (select batch s) ++ " " ++ encode (bestPair s))
