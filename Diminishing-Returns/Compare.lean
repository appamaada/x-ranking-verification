import Proof

/-! Run the exact Lean optimizer over all feasible tweet sets on small pools.
Input rows contain k followed by triples of author, thread and standalone value,
in increasing tweet-ID order. Earlier tweet IDs prefer inclusion in a tie. -/
open Diminishing

def run (xs : List Nat) : String := Id.run do
  let k := xs.head!
  let n := xs.length / 3
  let tweets := List.range n
  let author := fun (i : Nat) => xs[1+3*i]!
  let thread := fun (i : Nat) => xs[2+3*i]!
  let s : Nat → Rat := fun i => xs[3+3*i]!
  let w := fun (i : Nat) => (1 + 3 / (2:Rat)^i)/4
  let authors := (tweets.map author).eraseDups
  let size := min k (tweets.map thread).eraseDups.length
  let pages := fun (p : Nat) => tweets.filter fun i => !(p.testBit (n-1-i))
  let ps := (List.range (2^n)).filter fun p =>
    (pages p).length == size && ((pages p).map thread).eraseDups.length == size
  let V := ValueRise.values w authors author pages s
  let key := Exclusion.best V ps
  let some (u,id) := key | return "empty"
  let reps := ValueRise.representatives w authors author pages ps s
  let ordered := (pages id).mergeSort fun i j => decide (s j < s i ∨ (s i = s j ∧ i ≤ j))
  let first := reps.map fun a => (ordered.filter fun i => author i == a).head!
  let result := first ++ ordered.filter fun i => !first.contains i
  return s!"{u.num}/{u.den} {id} " ++ String.intercalate "," (result.map toString)

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let row ← stdin.getLine
    if row.isEmpty then break
    let data := (row.trimAscii.toString.splitOn " ").map String.toNat!
    IO.println (run data)
