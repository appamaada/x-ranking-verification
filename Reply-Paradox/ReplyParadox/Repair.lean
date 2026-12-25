import Std

/-!
# Ranking after individual discounts

One list holds the candidates of one author, in original input order. The
`base` field includes any adjustments already made before the two multipliers.
A `weight` is the candidate's individual factor, e.g. 3/4 for an in-network
reply, 1 for an in-network original. Arithmetic here is exact rational
arithmetic. We study the scoring step, before downstream selection.

Both versions keep the same candidates and the same sequence of diversity
multipliers. Only the key used to assign those multipliers changes. Output
lists are in diversity-rank order, with the original post attached to each
score. The input need not be sorted and equal keys keep input order.
-/
namespace ReplyParadox.Repair

structure Post where
  id : Nat
  base : Rat
  weight : Rat
  deriving Repr, DecidableEq

def Post.adjusted (p : Post) : Rat := p.base * p.weight

/-- Zero-based rank among this author's candidates. -/
def factor (k : Nat) : Rat := (3/4) * (1/2)^k + 1/4

@[simp] theorem factor_zero : factor 0 = 1 := by decide +kernel
theorem factor_one : factor 1 = 5/8 := by decide +kernel

theorem factor_floor (k : Nat) : 1/4 ≤ factor k := by
  have hp : (0 : Rat) ≤ 3/4 * (1/2)^k :=
    Rat.mul_nonneg (by decide +kernel) (Rat.pow_nonneg (by decide +kernel))
  simpa only [factor, Rat.zero_add] using
    (Rat.add_le_add_right (c := (1/4 : Rat))).mpr hp

theorem factor_decreases (k : Nat) : factor (k+1) < factor k := by
  unfold factor
  rw [Rat.pow_succ, Rat.add_lt_add_right, Rat.mul_lt_mul_left (by decide +kernel)]
  have hp : 0 < (1/2 : Rat)^k := Rat.pow_pos (by decide +kernel)
  simpa only [Rat.mul_one] using
    Rat.mul_lt_mul_of_pos_left (show (1/2 : Rat) < 1 by decide +kernel) hp

theorem factor_anti {i j : Nat} (h : i ≤ j) : factor j ≤ factor i := by
  induction h with
  | refl => exact Rat.le_refl
  | step h ih => exact Rat.le_trans (Rat.le_of_lt (factor_decreases _)) ih

theorem factor_cap (k : Nat) : factor k ≤ 1 := by
  simpa using factor_anti (Nat.zero_le k)

structure Award where
  post : Post
  multiplier : Rat
  deriving Repr, DecidableEq

def Award.score (a : Award) : Rat := a.post.adjusted * a.multiplier

def ahead (key : Post → Rat) (p q : Post) : Bool := decide (key q ≤ key p)

def ordered (key : Post → Rat) (ps : List Post) : List Post :=
  ps.mergeSort (ahead key)

def assign (key : Post → Rat) (ps : List Post) : List Award :=
  (ordered key ps).zipIdx.map fun (p, k) => ⟨p, factor k⟩

def original (ps : List Post) := assign Post.base ps
def repaired (ps : List Post) := assign Post.adjusted ps

private theorem ahead_trans (key : Post → Rat) (a b c : Post)
    (h : ahead key a b) (h' : ahead key b c) : ahead key a c := by
  simp only [ahead, decide_eq_true_eq] at *
  exact Rat.le_trans h' h

private theorem ahead_total (key : Post → Rat) (a b : Post) :
    (ahead key a b || ahead key b a) = true := by
  simp only [ahead, Bool.or_eq_true, decide_eq_true_eq]
  exact Rat.le_total

theorem ordered_descending (key : Post → Rat) (ps : List Post) :
    (ordered key ps).Pairwise (fun a b => key b ≤ key a) := by
  simpa only [ordered, ahead, decide_eq_true_eq] using
    List.pairwise_mergeSort (ahead_trans key) (ahead_total key) ps

/-- Every tied pair in the input appears in the same relative order. -/
theorem stable_ties (key : Post → Rat) {ps : List Post} {p q : Post}
    (tie : key p = key q) (h : [p,q].Sublist ps) :
    [p,q].Sublist (ordered key ps) := by
  apply List.sublist_mergeSort (ahead_trans key) (ahead_total key) _ h
  simp [ahead, tie]

@[simp] theorem assigned_posts (key : Post → Rat) (ps : List Post) :
    (assign key ps).map Award.post = ordered key ps := by
  unfold assign
  rw [List.map_map]
  exact List.zipIdx_map_fst _ _

theorem preserves_candidates (key : Post → Rat) (ps : List Post) :
    ((assign key ps).map Award.post).Perm ps := by
  rw [assigned_posts]
  exact List.mergeSort_perm _ _

/-- There is exactly one multiplier per position, even with repeated scores. -/
theorem schedule (key : Post → Rat) (ps : List Post) :
    (assign key ps).map Award.multiplier = (List.range ps.length).map factor := by
  unfold assign
  rw [List.map_map]
  change ((ordered key ps).zipIdx.map (factor ∘ Prod.snd)) = _
  rw [← List.map_map, List.zipIdx_map_snd, List.range_eq_range']
  simp [ordered]

theorem same_diversity (ps : List Post) :
    (repaired ps).map Award.multiplier = (original ps).map Award.multiplier := by
  rw [repaired, original, schedule, schedule]

def Nonnegative (ps : List Post) : Prop := ∀ p ∈ ps, 0 ≤ p.adjusted

theorem award_bounds (key : Post → Rat) {ps : List Post}
    (h : Nonnegative ps) {a : Award} (ha : a ∈ assign key ps) :
    a.post.adjusted * (1/4) ≤ a.score ∧ a.score ≤ a.post.adjusted := by
  obtain ⟨⟨p,k⟩, hm, rfl⟩ := List.mem_map.mp ha
  have hp : p ∈ ps := by
    have hh := List.mem_map_of_mem (f := Prod.fst) hm
    rw [List.zipIdx_map_fst] at hh
    exact List.mem_mergeSort.mp hh
  refine ⟨Rat.mul_le_mul_of_nonneg_left (factor_floor k) (h p hp), ?_⟩
  simpa only [Award.score, Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (factor_cap k) (h p hp)

theorem repaired_descending {ps : List Post} (h : Nonnegative ps) :
    (repaired ps).Pairwise (fun a b => b.score ≤ a.score) := by
  let xs := ordered Post.adjusted ps
  unfold repaired assign
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map, List.length_zipIdx] at hi hj
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, Award.score]
  have hi0 : 0 ≤ xs[i].adjusted :=
    h xs[i] (List.mem_mergeSort.mp (List.getElem_mem hi))
  have hij' := List.pairwise_iff_getElem.mp (ordered_descending Post.adjusted ps) i j hi hj hij
  have hj0 : 0 ≤ factor j := Rat.le_trans (by decide +kernel) (factor_floor j)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hij' hj0)
    (Rat.mul_le_mul_of_nonneg_left (factor_anti (Nat.le_of_lt hij)) hi0)

/-- For nonnegative scores this is the maximum, with 0 for an empty batch. -/
def peak (xs : List Rat) := xs.foldr max 0

def best (as : List Award) := peak (as.map Award.score)

theorem peak_nonnegative (xs : List Rat) : 0 ≤ peak xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    change 0 ≤ max x (peak xs)
    rw [Rat.max_def]
    split
    · exact ih
    · rename_i h; exact Rat.le_trans ih (Rat.le_of_lt (Rat.not_le.mp h))

theorem peak_le {xs : List Rat} {b : Rat} (b0 : 0 ≤ b)
    (h : ∀ x ∈ xs, x ≤ b) : peak xs ≤ b := by
  induction xs with
  | nil => exact b0
  | cons x xs ih =>
    change max x (peak xs) ≤ b
    rw [Rat.max_def]
    split
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    · exact h x (List.mem_cons_self ..)

theorem le_peak {xs : List Rat} {x : Rat} (h : x ∈ xs) : x ≤ peak xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change x ≤ max y (peak ys)
    rw [Rat.max_def]
    rcases List.mem_cons.mp h with rfl | hm
    · split
      · assumption
      · exact Rat.le_refl
    · split
      · exact ih hm
      · rename_i h'; exact Rat.le_trans (ih hm) (Rat.le_of_lt (Rat.not_le.mp h'))

/-- No ordering can increase the best individually adjusted score. -/
theorem best_bound (key : Post → Rat) {ps : List Post} (h : Nonnegative ps) :
    best (assign key ps) ≤ peak (ps.map Post.adjusted) := by
  apply peak_le (peak_nonnegative _)
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  apply Rat.le_trans (award_bounds key h ha).2
  have hp := (preserves_candidates key ps).mem_iff.mp
    (List.mem_map_of_mem (f := Award.post) ha)
  exact le_peak (List.mem_map_of_mem hp)

/-- The repair attains the best possible maximum. Diversity never reduces
    the leading individually adjusted score, even if several tie. -/
theorem best_repaired {ps : List Post} (h : Nonnegative ps) :
    best (repaired ps) = peak (ps.map Post.adjusted) := by
  apply Rat.le_antisymm (best_bound Post.adjusted h)
  apply peak_le (peak_nonnegative _)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hm : p ∈ ordered Post.adjusted ps := List.mem_mergeSort.mpr hp
  have hs := ordered_descending Post.adjusted ps
  cases ho : ordered Post.adjusted ps with
  | nil => rw [ho] at hm; contradiction
  | cons q qs =>
    rw [ho] at hm hs
    have hq : p.adjusted ≤ q.adjusted := by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Rat.le_refl
      · exact (List.pairwise_cons.mp hs).1 _ hm
    apply Rat.le_trans hq
    apply le_peak
    simp [assign, ho, List.zipIdx_cons, Award.score]

theorem no_worse_than_original {ps : List Post} (h : Nonnegative ps) :
    best (original ps) ≤ best (repaired ps) := by
  rw [best_repaired h]
  exact best_bound Post.base h

/-- The newer batch can be in any order and may even contain additional posts.
    It suffices that each old adjusted score has a weakly better replacement. -/
theorem best_monotone {ps qs : List Post} (hp : Nonnegative ps) (hq : Nonnegative qs)
    (improve : ∀ p ∈ ps, ∃ q ∈ qs, p.adjusted ≤ q.adjusted) :
    best (repaired ps) ≤ best (repaired qs) := by
  rw [best_repaired hp, best_repaired hq]
  apply peak_le (peak_nonnegative _)
  intro x hx
  obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hx
  obtain ⟨q, hmem', hle⟩ := improve p hmem
  exact Rat.le_trans hle (le_peak (List.mem_map_of_mem hmem'))

/-- Raising any subset of base scores, holding nonnegative weights fixed,
    cannot lower this author's best final score. -/
theorem pointwise_monotone {ps qs : List Post}
    (hlen : ps.length = qs.length)
    (base0 : ∀ p ∈ ps, 0 ≤ p.base)
    (weight0 : ∀ p ∈ ps, 0 ≤ p.weight)
    (improve : ∀ i (hi : i < ps.length) (hj : i < qs.length),
      ps[i].weight = qs[i].weight ∧ ps[i].base ≤ qs[i].base) :
    best (repaired ps) ≤ best (repaired qs) := by
  have hp : Nonnegative ps := fun p h => Rat.mul_nonneg (base0 p h) (weight0 p h)
  have score_le (i : Nat) (hi : i < ps.length) (hj : i < qs.length) :
      ps[i].adjusted ≤ qs[i].adjusted := by
    obtain ⟨hw, hb⟩ := improve i hi hj
    unfold Post.adjusted
    rw [← hw]
    exact Rat.mul_le_mul_of_nonneg_right hb (weight0 _ (List.getElem_mem hi))
  have hq : Nonnegative qs := by
    intro q h
    obtain ⟨i, hj, rfl⟩ := List.mem_iff_getElem.mp h
    have hi : i < ps.length := by omega
    exact Rat.le_trans (hp _ (List.getElem_mem hi)) (score_le i hi hj)
  apply best_monotone hp hq
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have hj : i < qs.length := by omega
  exact ⟨qs[i], List.getElem_mem hj, score_le i hi hj⟩

theorem ordered_pair (key : Post → Rat) (a b : Post) :
    ordered key [a,b] = if key b ≤ key a then [a,b] else [b,a] := by
  unfold ordered
  rw [List.mergeSort]
  simp [List.merge, ahead, List.MergeSort.Internal.splitInTwo]

/-- A reply and an original by the same followed author, reply first on a tie. -/
def author (replyBase : Rat) : List Post :=
  [⟨0, replyBase, 3/4⟩, ⟨1, 8, 1⟩]

def rival : List Post := [⟨2, 7, 1⟩]

/-- At the original rule's crossover, the rival goes from losing to winning.
    The repair keeps the author's original in first place on both inputs. -/
theorem crossover :
    best (original (author (79/10))) = 8 ∧
    best (original (author (81/10))) = 243/40 ∧
    best (original rival) = 7 ∧
    best (original (author (81/10))) < best (original rival) ∧
    best (original rival) < best (original (author (79/10))) ∧
    best (repaired (author (79/10))) = 8 ∧
    best (repaired (author (81/10))) = 8 ∧
    best (repaired rival) = 7 := by
  simp only [original, repaired, assign, author, ordered_pair]
  decide +kernel

end ReplyParadox.Repair
