import Semantics
import Counts

/-!
The conclusions here use the direct frequency counts over all 105 original
posts. All quantification over rankings is on the full sample, with no
assumption that a competing ranking has passed a diversity safety check.
-/
namespace Rolling
open Semantics (direct)

def winner (B : Nat) := ranking (choice B)

/-- A single feasible ordering simultaneously minimizes both concentration
    measures and maximizes author count at every pair of endpoints. -/
theorem pointwise (B : Nat) :
    Allowed (winner B) B ∧
    ∀ f, Allowed f B → ∀ i j, i < j → j ≤ 105 →
      Better (direct (winner B) i j) (direct f i j) := by
  obtain ⟨a,h⟩ := full_frontier B
  refine ⟨a, ?_⟩
  intro f hf i j hij hj
  unfold winner
  rw [← Semantics.window_eq_direct a.1 hij hj,
      ← Semantics.window_eq_direct hf.1 hij hj]
  exact h f hf i j hij hj

theorem identity_allowed (B : Nat) : Allowed id B := by
  have a : Reduction.Admissible id := by
    exact ⟨fun _ h => h, fun _ _ _ _ h => h, fun j h => ⟨j,h,rfl⟩,
      fun _ _ _ => rfl, fun _ _ _ _ h _ => h⟩
  exact ⟨a, fun i _ => by simp [Reduction.delta]⟩

theorem all_windows_safe (B : Nat) (i j : Nat) (hi : i < j) (hj : j ≤ 105) :
    Better (direct (winner B) i j) (direct id i j) :=
  (pointwise B).2 id (identity_allowed B) i j hi hj

def gains (f : Nat → Nat) := tally fun i j =>
  if (direct id i j).distinct < (direct f i j).distinct then 1 else 0

def clean35 (f : Nat → Nat) := sumLT (fun i =>
  if 35 ≤ (direct f i (i+35)).distinct then 1 else 0) 71

theorem gains_eq {f : Nat → Nat} (h : Reduction.Admissible f) :
    gains f = improved (compress f) := by
  have helper : ∀ i j, i < j → j ≤ 105 →
      ((direct id i j).distinct < (direct f i j).distinct ↔
       (core original i j).distinct < (core (compress f) i j).distinct) := by
    intro i j hi hj
    rw [← Semantics.window_eq_direct (identity_allowed 0).1 hi hj,
        ← Semantics.window_eq_direct h hi hj]
    simp only [window, addSingles, Nat.add_lt_add_iff_left]
    exact Iff.rfl
  apply Nat.le_antisymm <;> apply tally_le <;> intro i j hi hj <;> simp only [helper i j hi hj, Nat.le_refl]

theorem clean35_eq {f : Nat → Nat} (h : Reduction.Admissible f) :
    clean35 f = unique35 (compress f) := by
  apply Nat.le_antisymm <;> apply sumLT_le <;> intro i hi <;>
    rw [← Semantics.window_eq_direct h (show i < i+35 by omega) (by omega)] <;>
    exact Nat.le_refl _

/-- Sharp upper bounds, attained jointly by one explicit witness at every cap. -/
theorem exact_tradeoff (B : Nat) :
    Allowed (winner B) B ∧ gains (winner B) = frontier B ∧
    clean35 (winner B) = frontier35 B ∧
    ∀ f, Allowed f B → gains f ≤ frontier B ∧ clean35 f ≤ frontier35 B := by
  have a := (pointwise B).1
  refine ⟨a, (gains_eq a.1).trans (attained B).1,
    (clean35_eq a.1).trans (attained B).2, ?_⟩
  intro f hf
  rw [gains_eq hf.1, clean35_eq hf.1]
  exact upper_bounds B (p := compress f) (Reduction.reduce hf.1) ((Reduction.cap_iff hf.1).mp hf.2)

/-- The same lower bound on displacement holds against all admissible
    competitors. It is attained without hurting any window. -/
theorem minimum_displacement (k B : Nat) :
    (∃ f, Allowed f B ∧ k ≤ gains f) ↔ k ≤ 920 ∧ required k ≤ B := by
  rw [← inverse]
  constructor
  · rintro ⟨f,h,c⟩
    rw [gains_eq h.1] at c
    exact ⟨compress f, Reduction.reduce h.1, (Reduction.cap_iff h.1).mp h.2, c⟩
  · rintro ⟨p,h,c,t⟩
    refine ⟨winner B, (pointwise B).1, ?_⟩
    rw [(exact_tradeoff B).2.1]
    exact Nat.le_trans t (upper_bounds B h c).1

end Rolling
