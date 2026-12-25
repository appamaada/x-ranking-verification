import Std

/-!
For independent candidates (no thread conflict), sorting by *standalone*
relevance within each author gives an optimal selection. All scores are
rational. The order of display across authors does not affect utility.
-/
namespace Diminishing.Optimum

abbrev Weights := Nat → Rat

/-- Apply slot discounts from index j, zero-based. Apply this function to the
    selected tweets to value a page, not to the full pool and then filter. -/
def discounted (w : Weights) (j : Nat) : List Rat → List Rat
  | [] => []
  | x :: xs => w j * x :: discounted w (j + 1) xs

@[simp] theorem length_discounted (w : Weights) (j : Nat) (xs : List Rat) :
    (discounted w j xs).length = xs.length := by
  induction xs generalizing j <;> simp [discounted, *]

theorem discounted_take (w : Weights) (j n : Nat) (xs : List Rat) :
    discounted w j (xs.take n) = (discounted w j xs).take n := by
  induction xs generalizing j n with
  | nil => simp [discounted]
  | cons x xs ih => cases n <;> simp [discounted, ih]

theorem discounted_append (w : Weights) (j : Nat) (xs ys : List Rat) :
    discounted w j (xs ++ ys) =
      discounted w j xs ++ discounted w (j + xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [discounted]
  | cons x xs ih =>
    simp [discounted, ih, Nat.add_assoc, Nat.add_comm 1]

/-- At fixed count, taking the strongest tweets from an author is best.
    A sublist of the sorted pool represents any choice of tweets, with
    multiplicity. Slots on the left are recomputed from zero when j = 0. -/
theorem prefix_best {w : Weights} (hw : ∀ i, 0 ≤ w i)
    {xs ys : List Rat} (sorted : xs.Pairwise (· ≥ ·))
    (sub : ys.Sublist xs) (j : Nat) :
    (discounted w j ys).sum ≤ (discounted w j (xs.take ys.length)).sum := by
  induction xs generalizing ys j with
  | nil =>
    have : ys = [] := by simpa using sub
    simp [this]
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      obtain ⟨le, tail⟩ := List.pairwise_cons.mp sorted
      have hy : y ≤ x := by
        rcases List.mem_cons.mp (sub.subset List.mem_cons_self) with h | h
        · subst y; exact Rat.le_refl
        · exact le y h
      have ht : ys.Sublist xs := by simpa using sub.drop 1
      simp only [discounted, List.length_cons, List.take_succ_cons, List.sum_cons]
      exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left hy (hw j)))
        (Rat.add_le_add_left.mpr (ih tail ht (j+1)))

def net (c : Rat) (xs : List Rat) : Rat := xs.sum - c * xs.length

@[simp] theorem net_nil (c : Rat) : net c [] = 0 := by simp [net]; grind
theorem net_cons (c x : Rat) (xs : List Rat) :
    net c (x :: xs) = (x - c) + net c xs := by
  simp only [net, List.length_cons, List.sum_cons, Rat.natCast_add]
  grind

/-- Including all entries above the cutoff and none below maximizes
    the sum of margins above that cutoff. Ties may split across the cut. -/
theorem cutoff_bound {c : Rat} {kept spare : List Rat}
    (hi : ∀ x ∈ kept, c ≤ x) (lo : ∀ x ∈ spare, x ≤ c) (n : Nat) :
    net c ((kept ++ spare).take n) ≤ net c kept := by
  induction kept generalizing n with
  | nil =>
    simp only [List.nil_append, net_nil]
    have aux (zs : List Rat) (h : ∀ z ∈ zs, z ≤ c) : net c zs ≤ 0 := by
      induction zs with
      | nil => simp
      | cons z zs ih =>
        rw [net_cons]
        have := h z List.mem_cons_self
        have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        grind
    exact aux _ (fun y hy => lo y (List.mem_of_mem_take hy))
  | cons x xs ih =>
    have hx := hi x List.mem_cons_self
    have tail : ∀ y ∈ xs, c ≤ y := fun y hy => hi y (List.mem_cons_of_mem _ hy)
    cases n with
    | zero =>
      have h := ih tail 0
      simp only [List.take_zero, net_nil, net_cons] at h ⊢
      grind
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons, net_cons]
      exact Rat.add_le_add_left.mpr (ih tail k)

/-- A schedule for diminishing returns. Discounted values form a
    nonincreasing queue, so the largest remaining value is at some head. -/
structure Schedule (w : Weights) : Prop where
  first : w 0 = 1
  nonneg : ∀ i, 0 ≤ w i
  decreasing : ∀ i j, i ≤ j → w j ≤ w i

theorem queues_sorted {w : Weights} (hw : Schedule w)
    {xs : List Rat} (sorted : xs.Pairwise (· ≥ ·))
    (nn : ∀ x ∈ xs, 0 ≤ x) (j : Nat) :
    (discounted w j xs).Pairwise (· ≥ ·) := by
  induction xs generalizing j with
  | nil => simp [discounted]
  | cons x xs ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp sorted
    rw [discounted, List.pairwise_cons]
    refine ⟨?_, ih tail (fun y hy => nn y (List.mem_cons_of_mem _ hy)) (j+1)⟩
    have factors : ∀ (zs : List Rat) (k : Nat) (z : Rat), z ∈ discounted w k zs →
        ∃ i y, k ≤ i ∧ y ∈ zs ∧ z = w i * y := by
      intro zs
      induction zs with
      | nil => simp [discounted]
      | cons a as iha =>
        intro k z hz
        rw [discounted, List.mem_cons] at hz
        rcases hz with h | h
        · exact ⟨k, a, Nat.le_refl _, List.mem_cons_self, h⟩
        · obtain ⟨i,y,hk,hy,eq⟩ := iha _ z h
          exact ⟨i, y, by omega, List.mem_cons_of_mem _ hy, eq⟩
    intro z hz
    obtain ⟨i,y,hk,hy,rfl⟩ := factors _ _ z hz
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (le y hy) (hw.nonneg i))
      (Rat.mul_le_mul_of_nonneg_right (hw.decreasing j i (by omega)) (nn _ List.mem_cons_self))

/-- The selected list is a prefix. With a single shared cutoff c, no
    unselected marginal value exceeds any selected marginal value. -/
def Cut (w : Weights) (c : Rat) (pool chosen : List Rat) : Prop :=
  ∃ rest, pool = chosen ++ rest ∧
    (∀ x ∈ discounted w 0 chosen, c ≤ x) ∧
    (∀ x ∈ discounted w chosen.length rest, x ≤ c)

theorem one_author {w : Weights} {c : Rat} (hw : ∀ i, 0 ≤ w i)
    {pool chosen rival : List Rat} (sorted : pool.Pairwise (· ≥ ·))
    (hc : Cut w c pool chosen) (hr : rival.Sublist pool) :
    net c (discounted w 0 rival) ≤ net c (discounted w 0 chosen) := by
  have hp := prefix_best hw sorted hr 0
  rw [discounted_take] at hp
  have len := hr.length_le
  have h : net c (discounted w 0 rival) ≤ net c ((discounted w 0 pool).take rival.length) := by
    simp only [net, length_discounted, List.length_take, Nat.min_eq_left len]
    grind
  apply Rat.le_trans h
  obtain ⟨rest, rfl, hi, lo⟩ := hc
  rw [discounted_append, Nat.zero_add]
  exact cutoff_bound hi lo _

variable {A : Type}

abbrev Page (A : Type) := A → List Rat

def count (authors : List A) (page : Page A) : Nat :=
  (authors.map (fun a => (page a).length)).sum

def utility (w : Weights) (authors : List A) (page : Page A) : Rat :=
  (authors.map (fun a => (discounted w 0 (page a)).sum)).sum

/-- Global optimality for every page with no more slots. Each author occurs
    once in the author index. Any feasible rival is represented by listing
    that author's selected tweets in their standalone order. Its discounts
    are recomputed from the selected tweets, even if it skips stronger ones.

    The proof only needs nonnegative multipliers once a cut is supplied.
    The preceding queue lemma explains why a merge by best remaining head
    gives such a cut for a diminishing schedule and nonnegative scores. -/
theorem optimal {w : Weights} (hw : ∀ i, 0 ≤ w i)
    {authors : List A} {pool chosen rival : Page A} {c : Rat} (nn : 0 ≤ c)
    (sorted : ∀ a ∈ authors, (pool a).Pairwise (· ≥ ·))
    (cut : ∀ a ∈ authors, Cut w c (pool a) (chosen a))
    (valid : ∀ a ∈ authors, (rival a).Sublist (pool a))
    (cap : count authors rival ≤ count authors chosen) :
    utility w authors rival ≤ utility w authors chosen := by
  have aux : utility w authors rival - c * count authors rival ≤
      utility w authors chosen - c * count authors chosen := by
    clear cap
    induction authors with
    | nil => simp [utility, count]
    | cons a as ih =>
      have localBound := one_author hw (sorted a List.mem_cons_self)
        (cut a List.mem_cons_self) (valid a List.mem_cons_self)
      have rest := ih (fun b hb => sorted b (List.mem_cons_of_mem _ hb))
        (fun b hb => cut b (List.mem_cons_of_mem _ hb))
        (fun b hb => valid b (List.mem_cons_of_mem _ hb))
      simp only [net, length_discounted] at localBound
      simp only [utility, count, List.map_cons, List.sum_cons, Rat.natCast_add] at rest ⊢
      grind
  have over := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr cap) nn
  grind

/-- Inspect one available marginal per author. -/
def HeadsAtMost (w : Weights) (authors : List A) (pool page : Page A) (c : Rat) : Prop :=
  ∀ a ∈ authors, ∀ x xs, pool a = page a ++ x :: xs → w (page a).length * x ≤ c

variable [DecidableEq A]

def push (page : Page A) (a : A) (x : Rat) : Page A :=
  fun b => if b = a then page b ++ [x] else page b

/-- All traces of the repeated largest-head operation, with arbitrary ties.
    The number of steps can be chosen freely up to exhaustion. -/
inductive Greedy (w : Weights) (authors : List A) (pool : Page A) : Page A → Prop where
  | start : Greedy w authors pool (fun _ => [])
  | step {page : Page A} {a : A} {x : Rat} {xs : List Rat}
      (prev : Greedy w authors pool page) (ha : a ∈ authors)
      (next : pool a = page a ++ x :: xs)
      (best : HeadsAtMost w authors pool page (w (page a).length * x)) :
      Greedy w authors pool (push page a x)

private theorem ceiling_exists (xs : List Rat) : ∃ c : Rat, 0 ≤ c ∧ ∀ x ∈ xs, x ≤ c := by
  induction xs with
  | nil => exact ⟨0, Rat.le_refl, by simp⟩
  | cons x xs ih =>
    obtain ⟨c, nn, bound⟩ := ih
    rcases (Rat.le_total (a := x) (b := c)) with h | h
    · exact ⟨c,nn, by simpa using And.intro h bound⟩
    · refine ⟨x, Rat.le_trans nn h, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Rat.le_refl
      · exact Rat.le_trans (bound y hy) h

/-- The remaining queue after any prefix is still ordered. -/
private theorem suffix_sorted {w : Weights} {pool kept rest : List Rat}
    (ordered : (discounted w 0 pool).Pairwise (· ≥ ·))
    (eq : pool = kept ++ rest) :
    (discounted w kept.length rest).Pairwise (· ≥ ·) := by
  rw [eq, discounted_append, Nat.zero_add] at ordered
  exact (List.pairwise_append.mp ordered).2.1

theorem greedy_cut {w : Weights} (hw : Schedule w)
    {authors : List A} {pool chosen : Page A}
    (sorted : ∀ a ∈ authors, (pool a).Pairwise (· ≥ ·))
    (nn : ∀ a ∈ authors, ∀ x ∈ pool a, 0 ≤ x)
    (trace : Greedy w authors pool chosen) :
    ∃ c : Rat, 0 ≤ c ∧ ∀ a ∈ authors, Cut w c (pool a) (chosen a) := by
  have ordered := fun a ha => queues_sorted hw (sorted a ha) (nn a ha) 0
  induction trace with
  | start =>
    obtain ⟨c, nnc, bound⟩ :=
      ceiling_exists (authors.flatMap (fun a => discounted w 0 (pool a)))
    refine ⟨c, nnc, fun a ha => ⟨pool a, by simp, by simp [discounted], ?_⟩⟩
    exact fun y hy => bound y (List.mem_flatMap.mpr ⟨a, ha, hy⟩)
  | @step page a x xs _ ha next best ih =>
    obtain ⟨c, _, old⟩ := ih
    have le : w (page a).length * x ≤ c := by
      obtain ⟨rest,eq,_,lo⟩ := old a ha
      have := List.append_cancel_left (eq.symm.trans next)
      subst rest
      exact lo _ List.mem_cons_self
    have xpos := nn a ha x (by rw [next]; simp)
    refine ⟨_, Rat.mul_nonneg (hw.nonneg (page a).length) xpos, ?_⟩
    intro b hb
    obtain ⟨rest,eq,hi,_⟩ := old b hb
    by_cases h : b = a
    · subst b
      simp only [push, ite_true]
      refine ⟨xs, by simp [next], ?_, ?_⟩
      · rw [discounted_append, Nat.zero_add]
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact Rat.le_trans le (hi y hy)
        · simp only [discounted, List.mem_singleton] at hy
          rw [hy]
          exact Rat.le_refl
      · have tail := suffix_sorted (ordered a ha) next
        rw [discounted, List.pairwise_cons] at tail
        simpa using tail.1
    · simp only [push, h, ite_false]
      refine ⟨rest, eq, fun y hy => Rat.le_trans le (hi y hy), ?_⟩
      cases rest with
      | nil => simp [discounted]
      | cons z zs =>
        have head := best b hb z zs eq
        have tail := suffix_sorted (ordered b hb) eq
        rw [discounted, List.pairwise_cons] at tail
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact head
        · exact Rat.le_trans (tail.1 y hy) head

/-- Taking the best current head at every step achieves maximum utility,
    even against a rival that skips tweets and reindexes all its discounts. -/
theorem greedy_optimal {w : Weights} (hw : Schedule w)
    {authors : List A} {pool chosen rival : Page A}
    (sorted : ∀ a ∈ authors, (pool a).Pairwise (· ≥ ·))
    (nn : ∀ a ∈ authors, ∀ x ∈ pool a, 0 ≤ x)
    (trace : Greedy w authors pool chosen)
    (valid : ∀ a ∈ authors, (rival a).Sublist (pool a))
    (cap : count authors rival ≤ count authors chosen) :
    utility w authors rival ≤ utility w authors chosen := by
  obtain ⟨_, nnc, cut⟩ := greedy_cut hw sorted nn trace
  exact optimal hw.nonneg nnc sorted cut valid cap

end Diminishing.Optimum
