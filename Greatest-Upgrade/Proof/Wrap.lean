import Proof.Ranking

/-!
The four-author version of the original safety requirements. Pairwise
priority comparisons suffice for the rank requirement after the final sort.
-/
namespace ThreadChoice.Four
open Monotone

def Safe (f : Score → Page) : Prop :=
  (∀ s, Valid four (f s) ∧ ∀ p, Valid four p →
    p.length ≤ (f s).length ∧ ∀ k, distinct four p k ≤ distinct four (f s) k) ∧
  (∀ s t a, (∀ i, s i ≤ t i) → (∀ i, four.author i ≠ a → t i = s i) →
    a ∈ (f s).map four.author →
    a ∈ (f t).map four.author ∧
    1 + ((f t).map four.author).idxOf a ≤ 1 + ((f s).map four.author).idxOf a ∧
    ∃ y ∈ f t, four.author y = a ∧
      (∀ z ∈ f t, four.author z = a → t z ≤ t y) ∧
      (∀ z ∈ f s, four.author z = a → s z ≤ t y))

private theorem pick_of_mem {p : Nat → Nat} {s : Score} {i a : Nat}
    (hp : ∀ j, j < 4 → p j / 2 = j) (m : i ∈ ordered s p)
    (auth : four.author i = a) : i = p a := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((ranked_perm _ _).subset m)
  have ja : j = a := (hp j (List.mem_range.mp hj)).symm.trans auth
  rw [ja]

theorem wrap (p : Score → Nat → Nat) (auth : ∀ s i, i < 4 → p s i / 2 = i)
    (legal : ∀ s, Valid four (ordered s (p s)))
    (mono : ∀ s t a, a < 4 → (∀ i, s i ≤ t i) → (∀ i, four.author i ≠ a → t i = s i) →
      s (p s a) ≤ t (p t a) ∧
      ∀ j, j < 4 → ahead t (p t j) (p t a) → ahead s (p s j) (p s a)) :
    Safe (fun s => ordered s (p s)) := by
  constructor
  · intro s
    refine ⟨legal s,?_⟩
    intro q v
    have cap : q.length ≤ 4 := v.2.1
    have perm := ordered_authors s (auth s)
    have len := perm.length_eq
    rw [List.length_map, List.length_range] at len
    refine ⟨Nat.le_trans cap (Nat.le_of_eq len.symm),?_⟩
    intro k
    have nd := ((List.take_sublist k (ordered s (p s))).map _).nodup
      (perm.nodup_iff.mpr List.nodup_range)
    rw [distinct,distinct,firsts_id nd,List.length_take,len]
    have := (firsts_sub four.author (q.take k)).length_le
    rw [List.length_take] at this
    omega
  · intro s t a inc stay was
    have ha := List.mem_range.mp ((ordered_authors s (auth s)).subset was)
    have now := (ordered_authors t (auth t)).symm.subset (List.mem_range.mpr ha)
    have mem : p t a ∈ ordered t (p t) :=
      (ranked_perm _ _).mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr ha))
    obtain ⟨score,pres⟩ := mono s t a ha inc stay
    refine ⟨now, Nat.add_le_add_left (order_safe (auth s) (auth t) ha pres) 1,
      p t a,mem,auth t a ha,?_,?_⟩
    · intro z hz az
      rw [pick_of_mem (auth t) hz az]
      exact Rat.le_refl
    · intro z hz az
      rw [pick_of_mem (auth s) hz az]
      exact score

/-- Safety forces a four-author matching, irrespective of how a competing
rule orders its output or computes its choices. -/
theorem safe_tier {f} (h : Safe f) (s : Score) : f s ∈ tier four := by
  have v := h.1 s
  have valid4 : Valid four [0,3,4,7] := by simp [Valid,four,List.cons_subset]
  have coverage := (v.2 _ valid4).2 4
  have cap : (f s).length ≤ 4 := v.1.2.1
  rw [show distinct four [0,3,4,7] 4 = 4 by decide,distinct,
    List.take_of_length_le cap] at coverage
  have eq := (firsts_sub four.author (f s)).eq_of_length_le (Nat.le_trans cap coverage)
  have unique := firsts_unique four.author (f s)
  rw [eq] at unique coverage
  exact (tier_iff _ _).mpr ⟨⟨v.1,unique⟩,fun _ m => Nat.le_trans m.1.2.1 coverage⟩

end ThreadChoice.Four
