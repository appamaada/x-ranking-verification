import Proof.Rigidity

namespace ThreadChoice.Rigid

/-- An eligible, fully diverse page is a maximum matching whenever a
maximum matching fills the cap. This bridges the score theorem to actual
first appearances on the returned page. -/
theorem at_cap {b : Batch} {p : Page} {s : Score} (full : (reps b s).length = b.limit)
    (v : Valid b p) (covers : ∀ q, Valid b q → ∀ k, distinct b q k ≤ distinct b p k) :
    p ∈ tier b := by
  have cmp := covers (select b s) (valid b s) b.limit
  rw [distinct_eq,full,Nat.min_self,distinct,List.take_of_length_le v.2.1] at cmp
  have same := (firsts_sub b.author p).eq_of_length_le (Nat.le_trans v.2.1 cmp)
  have authors := firsts_unique b.author p
  rw [same] at cmp authors
  exact (tier_iff _ _).mpr ⟨⟨v,authors⟩,fun _ m => Nat.le_trans m.1.2.1 cmp⟩

/-- On any fixed batch where all eligible authors fit exactly once,
a no-loss upgrade cannot even change the selected set at a profile
without personal ties. Protection of position is unnecessary for this.
The no-loss and author-protection tests apply on all nonnegative profiles,
including comparisons with ties elsewhere. -/
theorem same_tweets {b : Batch} {f : Score → Page} {s : Score}
    (full : (reps b s).length = b.limit)
    (all : ∀ i ∈ b.eligible, b.author i ∈ (select b s).map b.author)
    (nn : NN b s)
    (strict : ∀ i ∈ select b s, ∀ j ∈ b.eligible, b.author i = b.author j →
      i ≠ j → s i ≠ s j)
    (validPage : ∀ t, NN b t → Valid b (f t) ∧
      ∀ p, Valid b p → ∀ k, distinct b p k ≤ distinct b (f t) k)
    (noLoss : ∀ t, NN b t → totalScore t (select b t) ≤ totalScore t (f t))
    (protect : ∀ t u, NN b t → NN b u → ∀ i ∈ f t, (∀ j, t j ≤ u j) →
      (∀ j, b.author j ≠ b.author i → u j = t j) →
      ∃ k ∈ f u, b.author k = b.author i ∧ t i ≤ u k) :
    (f s).Perm (select b s) := by
  rw [select_full full] at all strict
  have good : Upgrade b f :=
    ⟨fun t nn' => at_cap full (validPage t nn').1 (validPage t nn').2, noLoss, protect⟩
  exact no_ties good nn full all strict

end ThreadChoice.Rigid
