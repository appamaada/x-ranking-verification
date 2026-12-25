import Proof.Bridge

/-! No thread collisions. Sacha's original 8 and reply 8.1 × 0.75
compete with Ada's 7 for two places. The higher raw value wins the first
author slot in the baseline. The candidate calculation and comparison are exact. -/
namespace Diminishing.Independent
open Protection

def pool : Pool := ⟨[0,1,2], fun i => if i = 2 then 1 else 0, by decide⟩
def w (i : Nat) : Rat := 1/4 + (3/4) * ((1/2 : Rat)^i)
def raw : Scores := fun i => if i = 0 then 8 else if i = 1 then 81/10 else 7
def s : Scores := fun i => if i = 1 then raw i * (3/4) else raw i

def starting (i : Nat) := s i * w (slot pool raw i)
def oldOrder : List Nat := [2,1,0]
def baseline := oldOrder.take 2

def points (xs : List Nat) := Optimum.utility w [0,1] (Bridge.queues pool s xs)

theorem strict_gain :
    oldOrder.Perm pool.ids ∧ oldOrder.Pairwise (fun i j => starting j < starting i) ∧
    baseline = [2,1] ∧ page pool w s 2 = [0,2] ∧
    points baseline = 523/40 ∧ points (page pool w s 2) = 15 ∧
    points baseline < points (page pool w s 2) := by
  have cmp : (ordered pool w s) = [0,2,1] := by
    refine List.Perm.eq_of_pairwise (le := ahead (adjusted pool w s) s) ?_
      (ordered_sorted pool w s) ?_ ((ordered_perm pool w s).trans ?_)
    · intro a b _ _ h g
      unfold ahead higher at *
      grind
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true]
      decide +kernel
    · exact List.Perm.cons _ (List.Perm.swap _ _ _)
  have out : page pool w s 2 = [0,2] := by rw [page,cmp]; rfl
  rw [out]
  refine ⟨?_,?_,?_⟩
  · exact (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
      (List.Perm.swap _ _ _))
  · simp only [oldOrder, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true]
    decide +kernel
  · decide +kernel

end Diminishing.Independent
