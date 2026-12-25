import Main

/-! Relate the all-window theorem to the minimum number of intervening posts. -/
namespace Rolling

/-- All windows up to this length are free of repeated authors.
    A span of s corresponds to at least s-1 posts between repeats. -/
def span (B : Nat) := if B < 10 then 2 else if B < 43 then 12 else 20

def Clear (f : Nat → Nat) (s : Nat) :=
  ∀ i j, i < j → j ≤ 105 → j - i ≤ s → (Semantics.direct f i j).peak ≤ 1

private theorem peak_bound (p : Plan) (s : Nat)
    (ha : 34+s ≤ p.a) (hb : 1+s ≤ p.b) (hc : 35+s ≤ p.c)
    (hd : p.b+s ≤ p.d) (he : 26+s ≤ p.e) (i j : Nat) (width : j-i ≤ s) :
    (window p i j).peak ≤ 1 := by
  simp only [window, addSingles, core, fromCounts, Nat.max_le]
  refine ⟨?_, ⟨?_,?_⟩, ?_, ?_⟩
  · unfold present
    split <;> decide
  all_goals unfold hit
  all_goals repeat first | omega | split

theorem clear_winner (B : Nat) : Clear (winner B) (span B) := by
  intro i j hi hj h
  rw [← Semantics.window_eq_direct (pointwise B).1.1 hi hj]
  change (window (choice B) i j).peak ≤ 1
  unfold choice
  unfold span at h
  split
  · rename_i h6
    simp only [show B < 10 by omega, ite_true] at h
    exact peak_bound original 2 (by decide) (by decide) (by decide) (by decide) (by decide) i j h
  split
  · rename_i h10
    simp only [h10, ite_true] at h
    exact peak_bound small 2 (by decide) (by decide) (by decide) (by decide) (by decide) i j h
  split
  · rename_i h10 h43
    simp only [h10, h43, ite_false, ite_true] at h
    exact peak_bound medium 12 (by decide) (by decide) (by decide) (by decide) (by decide) i j h
  · rename_i h10 h43
    simp only [h10, h43, ite_false] at h
    exact peak_bound large 20 (by decide) (by decide) (by decide) (by decide) (by decide) i j h

private theorem collision (B : Nat) :
    ∃ i j : Nat, i < j ∧ j ≤ 105 ∧ j-i = span B + 1 ∧ 1 < (window (choice B) i j).peak := by
  by_cases a : B < 6
  · simp only [choice, span, a, show B < 10 by omega, ite_true]
    exact ⟨33,36,by decide⟩
  by_cases b : B < 10
  · simp only [choice, span, a, b, ite_false, ite_true]
    exact ⟨33,36,by decide⟩
  by_cases c : B < 43
  · simp only [choice, span, a, b, c, ite_false, ite_true]
    exact ⟨33,46,by decide⟩
  · simp only [choice, span, a, b, c, ite_false]
    exact ⟨25,46,by decide⟩

theorem spacing_optimal {B s : Nat} {f : Nat → Nat} (h : Allowed f B) (c : Clear f s) :
    s ≤ span B := by
  obtain ⟨i,j,hi,hj,width,peak⟩ := collision B
  apply Nat.le_of_not_gt
  intro too
  have cmp := ((full_frontier B).2 f h i j hi hj).2.1
  have small := c i j hi hj (by omega)
  rw [← Semantics.window_eq_direct h.1 hi hj] at small
  exact Nat.not_lt_of_ge (Nat.le_trans cmp small) peak

end Rolling
