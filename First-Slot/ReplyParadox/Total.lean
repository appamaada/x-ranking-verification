import ReplyParadox.TopK

/-!
# The top k never lose total score

Take the k highest final scores under each rule. The swap's sum is at least the
published rule's, for every feed and every k. The proof compares the total
excess above a threshold t. A swap replaces scores a and b*d with b and a*d,
where 0 ≤ a < b and d ≤ 1, so the excess above any t can only grow. Choosing
t as the swap's k-th highest score turns this into the statement about sums.
Only nonnegative scores are needed, with no lower limit on individual factors.
-/
namespace ReplyParadox.Total
open Repair TopK

def sum : List Award → Rat
  | [] => 0
  | a :: as => a.score + sum as

/-- Total excess above t. -/
def above (t : Rat) : List Award → Rat
  | [] => 0
  | a :: as => max (a.score - t) 0 + above t as

theorem above_append (t : Rat) (xs ys : List Award) :
    above t (xs ++ ys) = above t xs + above t ys := by
  induction xs with
  | nil => simp [above, Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append, above, ih, Rat.add_assoc]

theorem above_perm (t : Rat) {xs ys : List Award} (h : xs.Perm ys) :
    above t xs = above t ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [above, ih]
  | swap x y xs => simp only [above]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem above_nonneg (t : Rat) (xs : List Award) : 0 ≤ above t xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih => simp only [above]; grind

theorem sum_le (t : Rat) (xs : List Award) :
    sum xs ≤ (xs.length : Rat) * t + above t xs := by
  induction xs with
  | nil => simp [sum, above, Rat.add_zero]
  | cons x xs ih =>
    simp only [sum, above, List.length_cons, Rat.natCast_add, Rat.add_mul]
    grind

theorem sum_eq (t : Rat) {xs : List Award} (h : ∀ x ∈ xs, t ≤ x.score) :
    sum xs = (xs.length : Rat) * t + above t xs := by
  induction xs with
  | nil => simp [sum, above, Rat.add_zero]
  | cons x xs ih =>
    have hx := h x (by simp)
    have tail := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [sum, above, List.length_cons, Rat.natCast_add, Rat.add_mul, tail]
    grind

theorem above_zero (t : Rat) {xs : List Award} (h : ∀ x ∈ xs, x.score ≤ t) :
    above t xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    simp only [above, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    grind

/-- The two exchanged scores, against any threshold. -/
theorem exchange_excess {a b d t : Rat} (ha : 0 ≤ a) (ab : a < b) (d1 : d ≤ 1) :
    max (a - t) 0 + max (b * d - t) 0 ≤ max (b - t) 0 + max (a * d - t) 0 := by
  have hb : 0 ≤ b := Rat.le_trans ha (Rat.le_of_lt ab)
  have bd : b * d ≤ b := by simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left d1 hb
  have cross : 0 ≤ (b - a) * (1 - d) := Rat.mul_nonneg (by grind) (by grind)
  have expand : (b - a) * (1 - d) = b - a - b * d + a * d := by grind
  rw [expand] at cross
  grind

def Nonneg (ps : Feed) : Prop := ∀ xs ∈ ps, Nonnegative xs

theorem local_excess {f : Rule} (rule : StrictExchange f) {xs : List Post}
    (valid : Nonnegative xs) (t : Rat) : above t (original xs) ≤ above t (f xs) := by
  rcases rule xs with same | ⟨p, as, q, bs, ho, changed, better⟩
  · rw [same]; exact Rat.le_refl
  · have before : original xs = grants (p :: (as ++ q :: bs)) 0 := by
      rw [original, assign, ho]; rfl
    have hp : p ∈ xs := List.mem_mergeSort.mp (by change p ∈ ordered Post.base xs; simp [ho])
    have key := exchange_excess (t := t) (valid p hp) better (factor_cap (0 + 1 + as.length))
    rw [before, changed]
    simp only [grants_cons, grants_append, above, above_append, Award.score, factor_zero, Rat.mul_one]
    grind

theorem pool_excess {f : Rule} (rule : StrictExchange f) {ps : Feed} (valid : Nonneg ps) (t : Rat) :
    above t (pool original ps) ≤ above t (pool f ps) := by
  induction ps with
  | nil => exact Rat.le_refl
  | cons xs ps ih =>
    have head := local_excess rule (valid xs (by simp)) t
    have tail := ih fun ys hy => valid ys (List.mem_cons_of_mem _ hy)
    simp only [pool, List.map_cons, List.flatten_cons, above_append] at tail ⊢
    grind

/-- Sum of the k highest final scores. -/
def total (f : Rule) (ps : Feed) (k : Nat) : Rat := sum (((pool f ps).mergeSort prior).take k)

theorem top_k_total_for {f : Rule} (rule : StrictExchange f) {ps : Feed} (valid : Nonneg ps)
    (k : Nat) : total original ps k ≤ total f ps k := by
  let old := (pool original ps).mergeSort prior
  let new := (pool f ps).mergeSort prior
  have size : old.length = new.length := by
    have a := ids (f := original) (Repair.preserves_candidates Post.base) ps
    have b := ids (strict_preserves rule) ps
    have len := (a.trans b.symm).length_eq
    simp only [List.length_map] at len
    simp only [old, new, List.length_mergeSort, len]
  change sum (old.take k) ≤ sum (new.take k)
  have sorted : new.Pairwise (fun a b => prior a b = true) :=
    List.pairwise_mergeSort transitive TopK.total _
  have ordered : ∀ {x y : Award}, prior x y = true → y.score ≤ x.score := by
    intro x y h
    simp only [prior, decide_eq_true_eq] at h
    grind
  have takes : (old.take k).length = (new.take k).length := by simp only [List.length_take, size]
  rcases List.eq_nil_or_concat (new.take k) with none | ⟨front, last, some⟩
  · rw [none, List.length_nil] at takes
    rw [none, List.eq_nil_of_length_eq_zero takes]
    exact Rat.le_refl
  · let t := last.score
    have whole := List.take_append_drop k new
    have pairs := sorted
    rw [← whole, List.pairwise_append] at pairs
    have high : ∀ x ∈ new.take k, t ≤ x.score := by
      intro x hx
      have p := pairs.1
      rw [some, List.concat_eq_append, List.pairwise_append] at p
      rw [some, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ordered (p.2.2 x hx last (by simp))
      · exact Rat.le_refl
    have low : ∀ y ∈ new.drop k, y.score ≤ t := by
      intro y hy
      exact ordered (pairs.2.2 last (by rw [some]; simp) y hy)
    have exact_new : sum (new.take k) = ((new.take k).length : Rat) * t + above t new := by
      rw [sum_eq t high]
      conv => rhs; rw [← whole, above_append, above_zero t low]
      grind
    have bound_old : sum (old.take k) ≤ ((old.take k).length : Rat) * t + above t old := by
      have s := sum_le t (old.take k)
      have split := above_append t (old.take k) (old.drop k)
      rw [List.take_append_drop] at split
      have rest := above_nonneg t (old.drop k)
      grind
    have excess : above t old ≤ above t new := by
      rw [above_perm t (List.mergeSort_perm (pool original ps) prior),
        above_perm t (List.mergeSort_perm (pool f ps) prior)]
      exact pool_excess rule valid t
    rw [exact_new, ← takes]
    grind

/-- For any fixed feed and any k, the swap's k highest final scores add up to
at least as much as the published rule's. -/
theorem top_k_total {ps : Feed} (valid : Nonneg ps) (k : Nat) :
    total original ps k ≤ total Swap.score ps k :=
  top_k_total_for swap_is_strict valid k

end ReplyParadox.Total
