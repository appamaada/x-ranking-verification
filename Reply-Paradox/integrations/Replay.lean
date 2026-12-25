import AgainstAeneas
import Generic

open Aeneas Aeneas.Std Result value_model value_model.ReplyParadox
open ReplyParadox.Generic

namespace Replay

def scores (repair : Bool) (cs : List Candidate) : Option (List Float) :=
  let f := if repair then runRepaired else compute_value_scores
  match f FloatReal defaultWeights defaultContext (toSlice cs) |>.match with
  | .ok vs => some vs.scores.val
  | _ => none

theorem repaired_crowd :
    bestRank (scores true (crowd justBelow)) = some 1 ∧
    bestRank (scores true (crowd 0.08)) = some 1 ∧
    bestRank (scores true (crowd 0.079)) = some 1 ∧
    bestRank (scores true (crowd 0.081)) = some 1 := by
  native_decide

def table (r : Float) : List Candidate :=
  [{ a 0.0 with weighted_score := some r },
   { b with weighted_score := some 8.0 },
   { c with weighted_score := some 7.0 }]

theorem same_leader :
    (scores true (table 8.0)).map (List.map Float.toBits) =
      some (([3.75, 8.0, 7.0] : List Float).map Float.toBits) ∧
    (scores true (table 8.1)).map (List.map Float.toBits) =
      some (([3.796875, 8.0, 7.0] : List Float).map Float.toBits) := by
  native_decide

/-- A fixed diversity schedule does not ensure the same number of authors
in the highest two places. Input positions 0, 1, 2 belong to one author.
The other author's only post moves from second to third. -/
def tradeoff : List Candidate :=
  [{ b with weighted_score := some 10.0 },
   { a 0.0 with weighted_score := some 9.0 },
   { b with weighted_score := some 8.0 },
   { c with weighted_score := some 4.5 }]

def rivalRank (xs : Option (List Float)) : Option Nat :=
  match xs with
  | some [x, y, z, rival] => some (1 + ([x, y, z].filter fun t => decide (rival < t)).length)
  | _ => none

theorem top_two_can_lose_an_author :
    rivalRank (scores false tradeoff) = some 2 ∧
    rivalRank (scores true tradeoff) = some 3 := by
  native_decide

/-- Mirror integrations/Regression.rs, paired_vectors. Inputs only, no expected answers. -/
def probe (seed : Nat) : List Candidate :=
  (List.range (seed % 13)).map fun j =>
    let t := (seed+1)*7919 + 104729*j + 37*j*seed
    let x := post ((t/11)%3) (Float.ofNat ((t/19)%90) / 100.0) none
    { x with
      in_network := some (decide (seed % 5 ≠ 1))
      is_reply := decide (t%3 = 1)
      is_retweet := decide (t%3 = 2)
      weighted_score := if seed%7 = 3 then none else some (Float.ofNat ((t/5)%20)/10.0) }

def line (seed : Nat) : IO String := do
  let cs := probe seed
  let some xs := scores false cs | throw (IO.userError "published scorer failed")
  let some ys := scores true cs | throw (IO.userError "repaired scorer failed")
  let values := (xs ++ ys).map fun x => toString x.toBits
  return toString seed ++ "|" ++ String.intercalate "," values

end Replay

def main : IO Unit := do
  for i in [0:512] do
    IO.println (← Replay.line i)
