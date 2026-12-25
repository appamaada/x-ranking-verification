import ValueModel.LabelWindow

/-!
Run inside Asher Feldman's aeneas/lean Lake environment. No scorer is
reimplemented in this file. The concrete computation uses the Aeneas
translation and Asher's FloatReal instance. As in LabelWindow.lean,
native_decide trusts compilation and native floating point.
-/
open Aeneas Aeneas.Std Result

namespace value_model.ReplyParadox

abbrev Candidate := CandidateScoringInputs Float

/-- Two followed authors. Only the predicted probability that the viewer
replies is supplied. The post type is a separate field. -/
def a (p : Float) : Candidate := { post 1 p none with is_reply := true }
def b : Candidate := post 1 0.08 none
def c : Candidate := post 2 0.07 none

def runBatch (cs : List Candidate) : Option (List Float) :=
  match score_fresh_request FloatReal defaultWeights defaultContext (toSlice cs)
      (toSlice (List.replicate cs.length noLabel)) 200#usize |>.match with
  | .ok (vs, _) => some vs.scores.val
  | _ => none

def wins (x y : Candidate) : Bool :=
  match runBatch [x, y], runBatch [y, x] with
  | some [s, t], some [u, v] => decide (s > t) && decide (v > u)
  | _, _ => false

/-- Three distinct requests, also checked with input order reversed. -/
theorem tournament :
    wins (a 0.09) b = true ∧ wins b c = true ∧ wins c (a 0.09) = true := by
  native_decide

def lostLead : Bool :=
  match runBatch [a 0.079, b, c], runBatch [a 0.081, b, c] with
  | some [x, y, z], some [u, v, w] =>
    decide (x < y) && decide (z < y) && decide (x < u) &&
    decide (u < w) && decide (v < w) && (z.toBits == w.toBits)
  | _, _ => false

/-- Raising only the reply prediction increases that post's final score,
yet both posts now lose to the same unchanged rival. -/
theorem author_loses_first_place : lostLead = true := by native_decide

/-- Direct batch entry point with cached base scores, as in the demo. -/
def cached (replyBase : Float) : Option (List Float) :=
  let cs := [{ a 0.0 with weighted_score := some replyBase },
             { b with weighted_score := some 8.0 },
             { c with weighted_score := some 7.0 }]
  match compute_value_scores FloatReal defaultWeights defaultContext (toSlice cs) |>.match with
  | .ok vs => some vs.scores.val
  | _ => none

/-- Binary-exact scores, including the tie in stable input order. -/
theorem tight_loss :
    (cached 7.875).map (List.map Float.toBits) =
      some (([3.69140625, 8.0, 7.0] : List Float).map Float.toBits) ∧
    (cached 8.0).map (List.map Float.toBits) =
      some (([6.0, 5.0, 7.0] : List Float).map Float.toBits) := by
  native_decide


/-- Only one input changes by one representable step. -/
def justBelow : Float := Float.ofBits ((0.08 : Float).toBits - 1)

def crowd (p : Float) : List Candidate :=
  [a p, b] ++ (List.range 100).map (fun i => post (i + 2) 0.07 none)

/-- Competition rank of this author's best score. Higher scores strictly
ahead count, so ties among the 100 different rivals are harmless. -/
def bestRank (scores : Option (List Float)) : Option Nat :=
  match scores with
  | some (s :: t :: rest) =>
    some (1 + (rest.filter fun r => decide (s < r ∧ t < r)).length)
  | _ => none

theorem one_step_hundred_places :
    justBelow.toBits + 1 = (0.08 : Float).toBits ∧
    justBelow < 0.08 ∧
    bestRank (runBatch (crowd justBelow)) = some 1 ∧
    bestRank (runBatch (crowd 0.08)) = some 101 ∧
    bestRank (runBatch (crowd 0.079)) = some 1 ∧
    bestRank (runBatch (crowd 0.081)) = some 101 := by
  native_decide

end value_model.ReplyParadox
