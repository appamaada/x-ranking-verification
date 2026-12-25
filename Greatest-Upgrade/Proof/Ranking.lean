import Proof.Four

/-!
Sorting the four chosen tweets and comparing the resulting author positions.
These lemmas do not require the same tweet to represent an author twice.
-/
namespace ThreadChoice.Four
open Pointwise Monotone

theorem ordered_authors {p : Nat → Nat} (s : Score)
    (hp : ∀ i, i < 4 → p i / 2 = i) :
    ((ordered s p).map four.author).Perm (List.range 4) := by
  have eq : ((List.range 4).map p).map four.author = List.range 4 := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id)
      (fun i hi => hp i (List.mem_range.mp hi))).trans (List.map_id _)
  have perm := (ranked_perm s ((List.range 4).map p)).map four.author
  rw [eq] at perm
  exact perm

theorem ordered_sorted {p : Nat → Nat} (s : Score)
    (hp : ∀ i, i < 4 → p i / 2 = i) :
    (ordered s p).Pairwise (ahead s) := by
  have nd := (ordered_authors s hp).nodup_iff.mpr List.nodup_range
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at nd
  exact ((ranked_order s _).and nd).imp fun h =>
    h.1.resolve_left (fun e => h.2 (congrArg _ e))

/-- The returned index equals the number of authors ahead by score and ID. -/
theorem ordered_index {p : Nat → Nat} {a : Nat} (s : Score)
    (hp : ∀ i, i < 4 → p i / 2 = i) (ha : a < 4) :
    ((ordered s p).map four.author).idxOf a =
      ((List.range 4).filter fun j => decide (ahead s (p j) (p a))).length := by
  have perm := ranked_perm s ((List.range 4).map p)
  have mem : p a ∈ ordered s p :=
    perm.mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr ha))
  have nd := (ordered_authors s hp).nodup_iff.mpr List.nodup_range
  have pos := rank_idxOf_at_front (ordered_sorted s hp) nd mem []
  have eq : four.author (p a) = a := hp a ha
  have count := (perm.filter (fun y => decide (ahead s y (p a)))).length_eq
  rw [List.append_nil, eq, rank, ordered, count, List.filter_map, List.length_map] at pos
  exact Nat.add_left_cancel pos.symm

/-- If every author ahead of a after an update was already ahead of a,
then a has kept or improved their actual returned position. -/
theorem order_safe {p q : Nat → Nat} {s t : Score} {a : Nat}
    (hp : ∀ i, i < 4 → p i / 2 = i) (hq : ∀ i, i < 4 → q i / 2 = i)
    (ha : a < 4)
    (pres : ∀ j, j < 4 → ahead t (q j) (q a) → ahead s (p j) (p a)) :
    ((ordered t q).map four.author).idxOf a ≤
      ((ordered s p).map four.author).idxOf a := by
  rw [ordered_index t hq ha, ordered_index s hp ha]
  apply (List.filter_sublist.nodup List.nodup_range).length_le_of_subset
  intro j hj
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj ⊢
  exact ⟨hj.1, pres j hj.1 hj.2⟩

end ThreadChoice.Four
