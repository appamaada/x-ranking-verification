import ReplyParadox.Repair

/-!
A tight bound on the loss from a higher base score. The result uses the
individual factor range [3/4, 1], a leading diversity factor of 1 and the
upper bound of 1 on every other multiplier. Its magnitude is independent of
how many other posts the author has.
-/

namespace ReplyParadox.Repair

/-- All base scores are nonnegative, with individual factors in [3/4,1]. -/
def Standard (ps : List Post) : Prop :=
  ∀ p ∈ ps, 0 ≤ p.base ∧ 3/4 ≤ p.weight ∧ p.weight ≤ 1

theorem Standard.nonneg {ps : List Post} (h : Standard ps) : Nonnegative ps := by
  intro p hp
  have hh := h p hp
  exact Rat.mul_nonneg hh.1 (Rat.le_trans (by decide +kernel) hh.2.1)

/-- The first post by raw score has no diversity penalty. This gives
a lower bound on the author's original best score using *any* of their posts. -/
theorem first_floor {ps : List Post} (h : Standard ps) (p : Post) (hp : p ∈ ps) :
    p.base * (3/4) ≤ best (original ps) := by
  have hm : p ∈ ordered Post.base ps := List.mem_mergeSort.mpr hp
  have hs := ordered_descending Post.base ps
  cases ho : ordered Post.base ps with
  | nil => rw [ho] at hm; contradiction
  | cons q qs =>
    have hq : q ∈ ps := List.mem_mergeSort.mp (by
      change q ∈ ordered Post.base ps
      rw [ho]; simp)
    rw [ho] at hm hs
    have pq : p.base ≤ q.base := by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Rat.le_refl
      · exact (List.pairwise_cons.mp hs).1 _ hm
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right pq (by decide +kernel))
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (h q hq).2.1 (h q hq).1)
    apply le_peak
    simp [original, assign, ho, Award.score, Post.adjusted]

/-- Even allowing more posts, changed factors in range and changed input
order, the published rule retains at least 75% of the old maximum whenever
every old base score has a weakly larger counterpart in the new batch. -/
theorem retention {ps qs : List Post} (hp : Standard ps) (hq : Standard qs)
    (improve : ∀ p ∈ ps, ∃ q ∈ qs, p.base ≤ q.base) :
    best (original ps) * (3/4) ≤ best (original qs) := by
  have hold := best_bound Post.base hp.nonneg
  have nonneg : 0 ≤ best (original qs) := peak_nonnegative _
  have bound : peak (ps.map Post.adjusted) ≤ best (original qs) * (4/3) := by
    apply peak_le (Rat.mul_nonneg nonneg (by decide +kernel))
    intro x hx
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hmem, hge⟩ := improve p hm
    have f := first_floor hq q hmem
    have t : p.adjusted ≤ p.base := by
      simpa only [Post.adjusted, Rat.mul_one] using
        Rat.mul_le_mul_of_nonneg_left (hp p hm).2.2 (hp p hm).1
    grind
  unfold original at *
  grind

/-- The bound is attained exactly at a stable tie when the reply is first.
This is also an exact binary-fraction example for the Rust replay. -/
theorem tight :
    let before := [Post.mk 0 (63/8) (3/4), Post.mk 1 8 1]
    let after  := [Post.mk 0 8 (3/4), Post.mk 1 8 1]
    Standard before ∧ Standard after ∧
    best (original before) = 8 ∧ best (original after) = 6 ∧
    best (repaired before) = 8 ∧ best (repaired after) = 8 := by
  simp only [Standard, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, original, repaired, assign, ordered_pair]
  decide +kernel

end ReplyParadox.Repair
