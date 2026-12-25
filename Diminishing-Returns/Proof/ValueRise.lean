import Proof.Optimum
import Proof.Exclusion

/-!
A page ID denotes a fixed list of tweet IDs. A change to scores can
reorder an author's selected tweets, so simply comparing each tweet's
old and new discount would be invalid. Instead we compare counts above
every threshold. This proves that the score at every sorted position
weakly increases, even across ties, giving the hypotheses of Exclusion.
-/
namespace Diminishing.ValueRise
open Optimum

abbrev Scores := Nat → Rat
abbrev Pages := Nat → List Nat

def sorted (s : Scores) (xs : List Nat) : List Rat :=
  (xs.map s).mergeSort fun x y => decide (y ≤ x)

theorem descending (s : Scores) (xs : List Nat) :
    (sorted s xs).Pairwise (· ≥ ·) := by
  have h : (sorted s xs).Pairwise (fun x y => decide (y ≤ x) = true) := by
    apply List.pairwise_mergeSort
    · simp only [decide_eq_true_eq]
      exact fun _ _ _ ab bc => Rat.le_trans bc ab
    · simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => Rat.le_total
  exact h.imp fun p => of_decide_eq_true p

def above (xs : List Rat) (q : Rat) : Nat :=
  (xs.filter fun x => decide (q ≤ x)).length

private theorem above_eq (s : Scores) (ids : List Nat) (q : Rat) :
    above (sorted s ids) q = above (ids.map s) q :=
  ((List.mergeSort_perm _ _).filter _).length_eq

theorem above_mono {s t : Scores} {ids : List Nat} (inc : ∀ i ∈ ids, s i ≤ t i) (q : Rat) :
    above (sorted s ids) q ≤ above (sorted t ids) q := by
  rw [above_eq,above_eq]
  induction ids with
  | nil => exact Nat.le_refl _
  | cons i ids ih =>
    have le := inc i List.mem_cons_self
    have tail := ih (fun j hj => inc j (List.mem_cons_of_mem _ hj))
    simp only [above,List.map_cons,List.filter_cons,decide_eq_true_eq] at tail ⊢
    split <;> split <;> grind

private theorem none_above {y q : Rat} {ys : List Rat} (le : ∀ z ∈ ys, y ≥ z)
    (lt : ¬q ≤ y) : above ys q = 0 := by
  have empty : (ys.filter fun z => decide (q ≤ z)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz h
    exact lt (Rat.le_trans (of_decide_eq_true h) (le z hz))
  rw [above,empty,List.length_nil]

/-- Every new sorted position is at least as large as the old one.
Weighted sums thus increase for any fixed nonnegative weights. -/
theorem weighted_mono {w : Weights} (hw : ∀ i, 0 ≤ w i) {xs ys : List Rat}
    (len : xs.length = ys.length) (sx : xs.Pairwise (· ≥ ·)) (sy : ys.Pairwise (· ≥ ·))
    (h : ∀ q, above xs q ≤ above ys q) (j : Nat) :
    (discounted w j xs).sum ≤ (discounted w j ys).sum := by
  induction xs generalizing ys j with
  | nil =>
    have : ys = [] := by simpa using len.symm
    subst ys
    exact Rat.le_refl
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨leX,tailX⟩ := List.pairwise_cons.mp sx
      obtain ⟨leY,tailY⟩ := List.pairwise_cons.mp sy
      have xy : x ≤ y := by
        by_cases le : x ≤ y
        · exact le
        have impossible := h x
        have zero := none_above leY le
        simp only [above,List.filter_cons,decide_eq_true_eq,le,Rat.le_refl,
          ite_true,ite_false,List.length_cons] at impossible zero
        omega
      have tails : ∀ q, above xs q ≤ above ys q := by
        intro q
        by_cases qx : q ≤ x
        · have qy := Rat.le_trans qx xy
          have full := h q
          simpa only [above,List.filter_cons,decide_eq_true_eq,qx,qy,ite_true,
            List.length_cons,Nat.succ_le_succ_iff] using full
        · rw [none_above leX qx]
          exact Nat.zero_le _
      have rest := ih (Nat.succ.inj len) tailX tailY tails (j+1)
      simp only [discounted,List.sum_cons]
      exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left xy (hw j)))
        (Rat.add_le_add_left.mpr rest)

def byAuthor (author : Nat → Nat) (s : Scores) (ids : List Nat) : Page Nat :=
  fun a => sorted s (ids.filter fun i => decide (author i = a))

/-- Supply each author exactly once in authors to count every author once. -/
def values (w : Weights) (authors : List Nat) (author : Nat → Nat) (pages : Pages)
    (s : Scores) : Exclusion.Score :=
  fun p => utility w authors (byAuthor author s (pages p))

def has (author : Nat → Nat) (pages : Pages) : Exclusion.Has :=
  fun p a => decide (a ∈ (pages p).map author)

theorem rises {w : Weights} (hw : ∀ i, 0 ≤ w i)
    {author : Nat → Nat} {s t : Scores} {pages : Pages} {p : Nat}
    (inc : ∀ i ∈ pages p, s i ≤ t i) (authors : List Nat) :
    values w authors author pages s p ≤ values w authors author pages t p := by
  induction authors with
  | nil => exact Rat.le_refl
  | cons a rest ih =>
    let ids := (pages p).filter fun i => decide (author i = a)
    have len : (sorted s ids).length = (sorted t ids).length := by simp [sorted]
    have h := weighted_mono hw len (descending s ids) (descending t ids)
      (above_mono (fun i hi => inc i (List.mem_filter.mp hi).1)) 0
    simp only [values,utility,List.map_cons,List.sum_cons] at ih ⊢
    exact Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr ih)

/-- Concrete input to the visibility and rank theorem. No assumptions
on the arrangement of threads or on the number of repeats per author. -/
theorem improves {w : Weights} (hw : ∀ i, 0 ≤ w i)
    (authors : List Nat) (author : Nat → Nat) (pages : Pages) (ps : List Nat) (a : Nat)
    {s t : Scores} (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, author i ≠ a → t i = s i) :
    Exclusion.Improves (has author pages) ps (values w authors author pages s)
      (values w authors author pages t) a := by
  refine ⟨fun p _ => rises hw (fun i _ => inc i) authors,?_⟩
  intro p _ absent
  have no : a ∉ (pages p).map author := by simpa [has] using absent
  have eq : byAuthor author t (pages p) = byAuthor author s (pages p) := by
    funext b
    unfold byAuthor sorted
    have agree : ((pages p).filter fun i => decide (author i = b)).map t =
        ((pages p).filter fun i => decide (author i = b)).map s := by
      apply List.map_congr_left
      intro i hi
      apply fixed
      exact fun h => no (List.mem_map.mpr ⟨i,(List.mem_filter.mp hi).1,h⟩)
    rw [agree]
  simp only [values,eq]

/-- Full composition from individual score improvements through the
utility maximum and the exclusion-based ordering of its authors. -/
def representatives (w : Weights) (authors : List Nat) (author : Nat → Nat)
    (pages : Pages) (ps : List Nat) (s : Scores) : List Nat :=
  Exclusion.order (has author pages) ps authors (values w authors author pages s)

theorem protection {w : Weights} (hw : ∀ i, 0 ≤ w i)
    {authors : List Nat} (nd : authors.Nodup)
    {author : Nat → Nat} {pages : Pages} {ps : List Nat} {a : Nat} {s t : Scores}
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, author i ≠ a → t i = s i)
    (was : a ∈ representatives w authors author pages ps s) :
    a ∈ representatives w authors author pages ps t ∧
    (representatives w authors author pages ps t).idxOf a ≤
      (representatives w authors author pages ps s).idxOf a :=
  Exclusion.protection (improves hw authors author pages ps a inc fixed) nd was

end Diminishing.ValueRise
