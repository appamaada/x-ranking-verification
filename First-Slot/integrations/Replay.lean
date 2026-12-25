import AgainstAeneas
import Swap

open Aeneas Aeneas.Std Result value_model value_model.ReplyParadox
open ReplyParadox.Generic ReplyParadox.Swap

namespace Replay

inductive Policy where
  | published
  | full
  | narrow

def scores (policy : Policy) (cs : List Candidate) : Option (List Float) :=
  let f := match policy with
    | .published => compute_value_scores
    | .full => runRepaired
    | .narrow => runSwap
  match f FloatReal defaultWeights defaultContext (toSlice cs) |>.match with
  | .ok vs => some vs.scores.val
  | _ => none

theorem repaired_crowd :
    bestRank (scores .full (crowd justBelow)) = some 1 ∧
    bestRank (scores .full (crowd 0.08)) = some 1 ∧
    bestRank (scores .full (crowd 0.079)) = some 1 ∧
    bestRank (scores .full (crowd 0.081)) = some 1 := by
  native_decide

/-- At the neighboring binary64 values and the wider interval, the swap
retains first place. The published scorer falls to 101st at the tie. -/
def justAbove : Float := Float.ofBits ((0.08 : Float).toBits + 1)

theorem swap_crowd :
    justBelow < 0.08 ∧ (0.08 : Float) < justAbove ∧
    bestRank (scores .published (crowd justBelow)) = some 1 ∧
    bestRank (scores .published (crowd 0.08)) = some 101 ∧
    bestRank (scores .published (crowd justAbove)) = some 101 ∧
    bestRank (scores .narrow (crowd justBelow)) = some 1 ∧
    bestRank (scores .narrow (crowd 0.08)) = some 1 ∧
    bestRank (scores .narrow (crowd justAbove)) = some 1 ∧
    bestRank (scores .narrow (crowd 0.079)) = some 1 ∧
    bestRank (scores .narrow (crowd 0.081)) = some 1 := by
  native_decide

def table (r : Float) : List Candidate :=
  [{ a 0.0 with weighted_score := some r },
   { b with weighted_score := some 8.0 },
   { c with weighted_score := some 7.0 }]

theorem same_leader :
    (scores .full (table 8.0)).map (List.map Float.toBits) =
      some (([3.75, 8.0, 7.0] : List Float).map Float.toBits) ∧
    (scores .full (table 8.1)).map (List.map Float.toBits) =
      some (([3.796875, 8.0, 7.0] : List Float).map Float.toBits) := by
  native_decide

/-- Compare the swap to the exact base-score examples from the demo. -/
theorem swap_same_leader :
    (scores .narrow (table 7.875)).map (List.map Float.toBits) =
      some (([3.69140625, 8.0, 7.0] : List Float).map Float.toBits) ∧
    (scores .narrow (table 8.0)).map (List.map Float.toBits) =
      some (([3.75, 8.0, 7.0] : List Float).map Float.toBits) ∧
    (scores .narrow (table 8.1)).map (List.map Float.toBits) =
      some (([3.796875, 8.0, 7.0] : List Float).map Float.toBits) := by
  native_decide

/-- A fixed diversity schedule does not ensure the same number of authors
in the highest two places. Input positions 0, 1, 2 belong to one author.
The other author's only post drops to third under the full reorder.
The narrow rule leaves the published scores unchanged here. -/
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
    rivalRank (scores .published tradeoff) = some 2 ∧
    rivalRank (scores .full tradeoff) = some 3 ∧
    rivalRank (scores .narrow tradeoff) = some 2 ∧
    (scores .narrow tradeoff).map (List.map Float.toBits) =
      (scores .published tradeoff).map (List.map Float.toBits) := by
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
  let some xs := scores .published cs | throw (IO.userError "published scorer failed")
  let some ys := scores .full cs | throw (IO.userError "full reorder failed")
  let some zs := scores .narrow cs | throw (IO.userError "first-slot swap failed")
  let values := (xs ++ ys ++ zs).map fun x => toString x.toBits
  return toString seed ++ "|" ++ String.intercalate "," values

end Replay

def main : IO Unit := do
  for i in [0:512] do
    IO.println (← Replay.line i)
