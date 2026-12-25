import Proof

open Diminishing

def writeIDs (xs : List Nat) : IO Unit := IO.println (String.intercalate "," (xs.map toString))

def main : IO Unit := do
  let b : Protection.Pool := ⟨[0,1,2,3,4], fun i => i%2, by decide⟩
  for n in [:243] do
    let s : Nat → Rat := fun i => ((n / 3^(4-i)) % 3 : Nat)
    for k in [:6] do
      writeIDs (Protection.page b Independent.w s k)
  for x in [:10] do
    for a in [:10] do
      for y in [:10] do
        let ids := match Price.cutoff (5/8) x a y with
          | .both => if x ≥ y then [0,2] else [2,0]
          | .split => [2,1]
        writeIDs ids
