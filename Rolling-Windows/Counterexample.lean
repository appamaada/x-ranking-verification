import Arbitrary

/-! A six-post feed for which no feasible candidate maximizes author count
    in every window simultaneously, even with just one rank of freedom. -/
namespace Counterexample
open Arbitrary

def feed : List Nat := [1,2,3,4,5,6]

/-- The original post order spells ABCCBA. -/
def author (id : Nat) : Nat := if id ≤ 3 then id else 7 - id

def leftPlan : List Nat := [1,2,3,4,6,5]  -- ABCCAB
def rightPlan : List Nat := [1,2,3,5,4,6] -- ABCBCA

def Legal (ys : List Nat) : Prop := Feasible author feed 1 ys

private def quick (ys : List Nat) : Bool :=
  decide (displacement feed ys ≤ 1) &&
  ((feed.map author).eraseDups.all fun a => decide (Protected author feed ys a))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem enumeration :
    (Optimizer.perms feed).filter quick = [feed,rightPlan,leftPlan] := by decide

theorem left_legal : Legal leftPlan := by
  apply feasible_iff.mpr
  refine ⟨Optimizer.mem_perms.mpr (List.isPerm_iff.mp ?_), ?_, ?_⟩ <;> decide

theorem right_legal : Legal rightPlan := by
  apply feasible_iff.mpr
  refine ⟨Optimizer.mem_perms.mpr (List.isPerm_iff.mp ?_), ?_, ?_⟩ <;> decide

/-- Every legal ordering is one of the three plans, and all three are safe. -/
theorem exactly_three (ys : List Nat) :
    Legal ys ↔ ys = feed ∨ ys = rightPlan ∨ ys = leftPlan := by
  constructor
  · intro h
    have hm : ys ∈ (Optimizer.perms feed).filter quick := by
      refine List.mem_filter.mpr ⟨Optimizer.mem_perms.mpr h.samePosts, ?_⟩
      simp only [quick, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_eraseDups]
      exact ⟨displacement_le.mpr h.capped, h.authors⟩
    rw [enumeration] at hm
    simpa using hm
  · rintro (rfl | rfl | rfl)
    · exact identity_feasible author feed 1
    · exact right_legal
    · exact left_legal

def diversity (ys : List Nat) (w : Window) : Nat := (profile author ys w).distinct

/-- Ranks 2 through 5, inclusive. Windows use zero-based start and length. -/
def wide : Window := (1, 4)

/-- Ranks 3 through 4, inclusive. -/
def narrow : Window := (2, 2)

theorem conflicting_gains :
    diversity feed wide = 2 ∧ diversity leftPlan wide = 3 ∧
    diversity feed narrow = 1 ∧ diversity rightPlan narrow = 2 := by decide

theorem incompatible (ys : List Nat) (hy : Legal ys) :
    ¬ (diversity leftPlan wide ≤ diversity ys wide ∧
       diversity rightPlan narrow ≤ diversity ys narrow) := by
  rcases (exactly_three ys).mp hy with rfl | rfl | rfl <;> decide

/-- Requiring a winner in *every* window can be impossible even if one
    compares distinct authors alone and ignores the other two metrics. -/
theorem no_pointwise_greatest :
    ¬ ∃ ys, Legal ys ∧ ∀ zs, Legal zs → ∀ w ∈ windows feed.length,
        diversity zs w ≤ diversity ys w := by
  rintro ⟨ys, hy, greatest⟩
  exact incompatible ys hy
    ⟨greatest leftPlan left_legal wide (by decide),
     greatest rightPlan right_legal narrow (by decide)⟩

/-- Both repairs tie for the scalar optimum, improving one window each. -/
theorem tied_optima :
    gain author feed leftPlan = 1 ∧ gain author feed rightPlan = 1 ∧
    ∀ ys, Legal ys → gain author feed ys ≤ 1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro ys hy
  rcases (exactly_three ys).mp hy with rfl | rfl | rfl <;> decide

end Counterexample
