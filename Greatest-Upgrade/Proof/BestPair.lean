import Proof.Pointwise

/-!
For the fully eligible two-author, two-thread batch, the author with the
highest available score goes first (Sacha wins author ties). When that
author has two equally good tweets, pick the matching with the highest
remaining score for the other author. The diagonal wins a final tie.
-/
namespace ThreadChoice.Pointwise
open Monotone

def bestPair (s : Score) : Page :=
  if max (s 2) (s 3) ≤ max (s 0) (s 1) then
    if s 1 < s 0 ∨ (s 0 = s 1 ∧ s 2 ≤ s 3) then [0,3] else [1,2]
  else
    if s 2 < s 3 ∨ (s 3 = s 2 ∧ s 1 ≤ s 0) then [3,0] else [2,1]

theorem bestPair_tier (s : Score) : bestPair s ∈ tier batch := by
  rw [bestPair,four_pages]
  split <;> split <;> decide

theorem bestPair_sorted (s : Score) :
    (bestPair s).Pairwise (fun i j => s j ≤ s i) := by
  rw [bestPair]
  split <;> split <;> simp <;> grind

private theorem covers (s : Score) :
    Valid batch (bestPair s) ∧ ∀ p, Valid batch p →
    p.length ≤ (bestPair s).length ∧ ∀ k, distinct batch p k ≤ distinct batch (bestPair s) k := by
  have good := ((tier_iff _ _).mp (bestPair_tier s)).1
  have m : (bestPair s).length = 2 := by rw [bestPair]; split <;> split <;> rfl
  refine ⟨good.1,?_⟩
  intro q v
  have n : q.length ≤ 2 := v.2.1
  refine ⟨by omega,?_⟩
  intro k
  have nd := ((List.take_sublist k (bestPair s)).map _).nodup good.2
  rw [distinct,distinct,firsts_id nd,List.length_take]
  have := (firsts_sub batch.author (q.take k)).length_le
  rw [List.length_take] at this
  omega

set_option maxHeartbeats 1500000 in
theorem bestPair_safe : Safe bestPair := by
  refine ⟨covers,?_⟩
  intro s t a inc stay was
  have cases : a = 0 ∨ a = 1 := by
    rw [bestPair] at was
    split at was <;> split at was <;> simp [batch] at was <;> grind
  have h0 := inc 0
  have h1 := inc 1
  have h2 := inc 2
  have h3 := inc 3
  clear inc was
  rcases cases with rfl | rfl
  · have u := stay 2 (by decide)
    have v := stay 3 (by decide)
    clear stay
    rw [bestPair,bestPair]
    split <;> split <;> split <;> split <;>
      simp [batch,List.idxOf_cons] <;> grind
  · have u := stay 0 (by decide)
    have v := stay 1 (by decide)
    clear stay
    rw [bestPair,bestPair]
    split <;> split <;> split <;> split <;>
      simp [batch,List.idxOf_cons] <;> grind

private theorem diag_bound {s : Score}
    (a : s 1 ≤ s 0 ∨ s 1 < s 3) (b : s 2 ≤ s 0 ∨ s 2 < s 3) :
    s 0 + s 3 ≤ totalScore s (bestPair s) := by
  rw [bestPair]
  split <;> split <;> simp [totalScore] <;> grind

private theorem anti_bound {s : Score}
    (a : s 0 < s 1 ∨ s 0 < s 2) (b : s 3 ≤ s 1 ∨ s 3 ≤ s 2) :
    s 1 + s 2 ≤ totalScore s (bestPair s) := by
  rw [bestPair]
  split <;> split <;> simp [totalScore] <;> grind

theorem bestPair_dominates (s : Score) :
    totalScore s (select batch s) ≤ totalScore s (bestPair s) := by
  have mem := reps_tier batch s
  have diag := reps_opt batch s [0,3] (by rw [four_pages]; decide)
  have anti := reps_opt batch s [1,2] (by rw [four_pages]; decide)
  rw [four_pages] at mem
  simp at mem
  have two : (reps batch s).length = 2 := by
    rcases mem with e|e|e|e <;> simp [e]
  rw [select,extra,two,show batch.limit = 2 from rfl]
  simp
  rcases mem with e | e | e | e
  · rw [e] at anti ⊢
    have a := anti 1 (by simp) (by decide)
    have b := anti 2 (by simp) (by decide)
    simp [ahead] at a b
    have h := diag_bound (s := s) (by grind) (by grind)
    simp [totalScore] at h ⊢
    grind
  · rw [e] at diag ⊢
    have a := diag 0 (by simp) (by decide)
    have b := diag 3 (by simp) (by decide)
    simp [ahead] at a b
    have h := anti_bound (s := s) (by grind) (by grind)
    simp [totalScore] at h ⊢
    grind
  · rw [e] at diag ⊢
    have a := diag 0 (by simp) (by decide)
    have b := diag 3 (by simp) (by decide)
    simp [ahead] at a b
    have h := anti_bound (s := s) (by grind) (by grind)
    simp [totalScore] at h ⊢
    grind
  · rw [e] at anti ⊢
    have a := anti 1 (by simp) (by decide)
    have b := anti 2 (by simp) (by decide)
    simp [ahead] at a b
    have h := diag_bound (s := s) (by grind) (by grind)
    simp [totalScore] at h ⊢
    grind

def pairTie : Score
  | 0 => 10
  | 1 => 10
  | 2 => 9
  | 3 => 2
  | _ => 0

theorem bestPair_strict :
    select batch pairTie = [0,3] ∧ bestPair pairTie = [1,2] ∧
    totalScore pairTie (select batch pairTie) = 12 ∧
    totalScore pairTie (bestPair pairTie) = 19 := by decide +kernel

end ThreadChoice.Pointwise
