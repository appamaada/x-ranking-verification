import Proof.Protection
import Proof.Optimum

/-!
The actual mergeSort/take page used for protection also meets the
optimality certificate. The author queues are read directly from the
merged list. A rival may skip any positions in any author's queue, with
all discounts recomputed on the rival's own selected tweets.
-/
namespace Diminishing.Bridge
open Protection Optimum

def own (b : Pool) (ids : List Nat) (a : Nat) : List Nat :=
  ids.filter fun i => decide (b.author i = a)

def queues (b : Pool) (s : Scores) (ids : List Nat) : Page Nat :=
  fun a => (own b ids a).map s

variable {b : Pool} {w s : Scores} {x y : Nat}

private theorem slot_le (same : b.author x = b.author y) (hi : higher s x y) :
    slot b s x ≤ slot b s y := by
  apply (List.filter_sublist.nodup b.unique).length_le_of_subset
  intro i h
  simp only [List.mem_filter,decide_eq_true_eq,same,higher] at h ⊢
  unfold higher at hi
  grind

/-- Within one author, the final ordering agrees with standalone priority. -/
theorem same_author (hw : Schedule w) (pos : ∀ i ∈ b.ids, 0 ≤ s i)
    (hy : y ∈ b.ids) (same : b.author x = b.author y)
    (prior : ahead (adjusted b w s) s x y) : higher s x y := by
  by_cases rev : higher s y x
  · have syx : s x ≤ s y := by unfold higher at rev; grind
    have low : adjusted b w s x ≤ adjusted b w s y :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right syx (hw.nonneg _))
        (Rat.mul_le_mul_of_nonneg_left (hw.decreasing _ _ (slot_le same.symm rev)) (pos y hy))
    unfold ahead at prior
    grind
  unfold higher at rev ⊢
  unfold ahead higher at prior
  grind

theorem queue_order (hw : Schedule w) (pos : ∀ i ∈ b.ids, 0 ≤ s i) (a : Nat) :
    (own b (ordered b w s) a).Pairwise (higher s) := by
  unfold own
  apply ((ordered_sorted b w s).filter _).imp_of_mem
  intro x y hx hy prior
  simp only [List.mem_filter,decide_eq_true_eq] at hx hy
  exact same_author hw pos ((ordered_perm b w s).subset hy.1) (hx.2.trans hy.2.symm) prior

private theorem slot_at (hw : Schedule w) (pos : ∀ i ∈ b.ids, 0 ≤ s i)
    {a : Nat} {pre post : List Nat} (split : own b (ordered b w s) a = pre ++ x :: post) :
    slot b s x = pre.length := by
  have ord := queue_order hw pos a
  rw [split,List.pairwise_append,List.pairwise_cons] at ord
  have mem : x ∈ own b (ordered b w s) a := by rw [split]; simp
  have ax : b.author x = a := of_decide_eq_true (List.mem_filter.mp mem).2
  let pred := fun y => decide (higher s y x)
  have lengthEq : slot b s x = ((own b (ordered b w s) a).filter pred).length := by
    unfold own
    rw [List.filter_filter, ((ordered_perm b w s).filter _).length_eq]
    unfold slot
    congr 1
    apply List.filter_congr
    intro i _
    simp [ax, pred, Bool.and_comm]
  have keep : pre.filter pred = pre :=
    List.filter_eq_self.mpr fun y hy => decide_eq_true (ord.2.2 y hy x (by simp))
  have drop : (x :: post).filter pred = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi yes
    have h := of_decide_eq_true yes
    rcases List.mem_cons.mp hi with rfl | m
    · simp [higher] at h
    · have h' := ord.2.1.1 i m
      unfold higher at h h'
      grind
  rw [lengthEq,split,List.filter_append,keep,drop,List.append_nil]

private theorem discount_map (b : Pool) (w s : Scores) (xs : List Nat) (j : Nat)
    (atSlot : ∀ pre x post, xs = pre ++ x :: post → slot b s x = j + pre.length) :
    discounted w j (xs.map s) = xs.map (adjusted b w s) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    have h : slot b s x = j := by simpa using atSlot [] x xs rfl
    have tail : discounted w (j + 1) (xs.map s) = xs.map (adjusted b w s) := by
      apply ih
      intro pre y post eq
      have hy := atSlot (x :: pre) y post (by rw [eq]; rfl)
      rw [hy,List.length_cons]
      omega
    rw [List.map_cons,discounted,tail,List.map_cons]
    congr 1
    rw [adjusted,h,Rat.mul_comm]

private theorem cutoff_between {xs ys : List Nat}
    (hw : Schedule w) (pos : ∀ i ∈ b.ids, 0 ≤ s i) (split : ordered b w s = xs ++ ys) :
    ∃ c : Rat, 0 ≤ c ∧ (∀ x ∈ xs, c ≤ adjusted b w s x) ∧
      (∀ y ∈ ys, adjusted b w s y ≤ c) := by
  have nn : ∀ i ∈ xs ++ ys, 0 ≤ adjusted b w s i := by
    intro i hi
    rw [← split] at hi
    exact Rat.mul_nonneg (pos i ((ordered_perm b w s).subset hi)) (hw.nonneg _)
  have ord := ordered_sorted b w s
  rw [split,List.pairwise_append] at ord
  have le : ∀ i j, ahead (adjusted b w s) s i j → adjusted b w s j ≤ adjusted b w s i := by
    intro i j h
    unfold ahead at h
    grind
  cases ys with
  | nil => exact ⟨0,Rat.le_refl,fun x hx => nn x (by simp [hx]),by simp⟩
  | cons y ys =>
    refine ⟨adjusted b w s y,nn y (by simp),
      fun x hx => le x y (ord.2.2 x hx y List.mem_cons_self),?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact Rat.le_refl
    · exact le y i ((List.pairwise_cons.mp ord.2.1).1 i m)


/-- A common cutoff separates chosen and unchosen marginals across all
authors. In particular every chosen tweet uses its actual selected slot. -/
theorem page_cut (hw : Schedule w) (pos : ∀ i ∈ b.ids, 0 ≤ s i) (k : Nat) :
    ∃ c : Rat, 0 ≤ c ∧ ∀ a, Cut w c (queues b s (ordered b w s) a)
      (queues b s (page b w s k) a) := by
  let xs := page b w s k
  let ys := (ordered b w s).drop k
  have split : ordered b w s = xs ++ ys := (List.take_append_drop k _).symm
  obtain ⟨c,nn,hi,lo⟩ := cutoff_between hw pos split
  refine ⟨c,nn,?_⟩
  intro a
  have sep : own b (ordered b w s) a = own b xs a ++ own b ys a := by
    unfold own
    rw [split,List.filter_append]
  refine ⟨queues b s ys a,?_,?_,?_⟩
  · unfold queues
    rw [sep,List.map_append]
  · have eq : discounted w 0 (queues b s xs a) = (own b xs a).map (adjusted b w s) := by
      apply discount_map
      intro pre i post h
      rw [Nat.zero_add]
      apply slot_at hw pos (a := a) (post := post ++ own b ys a)
      rw [sep,h,List.append_assoc,List.cons_append]
    intro x hx
    rw [eq] at hx
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hx
    exact hi i (List.mem_filter.mp hi').1
  · have eq : discounted w (queues b s xs a).length (queues b s ys a) =
        (own b ys a).map (adjusted b w s) := by
      apply discount_map
      intro pre i post h
      have atI := slot_at hw pos (a := a) (pre := own b xs a ++ pre) (x := i)
        (post := post) (by rw [sep,h,List.append_assoc])
      simpa only [queues,List.length_map,List.length_append] using atI
    intro x hx
    rw [eq] at hx
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hx
    exact lo i (List.mem_filter.mp hi').1

/-- The same executable page whose first-position and best-score
guarantees were proved in Protection.monotone is a utility maximum.
Use a duplicate-free author list covering the pool to measure the full
page. Every rival chooses a sublist of each author's queue of scores,
allowing it to skip any tweets and recompute all slot discounts. -/
theorem page_optimal (hw : Schedule w) (pos : ∀ i ∈ b.ids, 0 ≤ s i) (k : Nat)
    {authors : List Nat} {rival : Page Nat}
    (valid : ∀ a ∈ authors, (rival a).Sublist (queues b s (ordered b w s) a))
    (cap : count authors rival ≤ count authors (queues b s (page b w s k))) :
    utility w authors rival ≤ utility w authors (queues b s (page b w s k)) := by
  obtain ⟨c,nn,cut⟩ := page_cut hw pos k
  refine optimal hw.nonneg nn ?_ (fun a _ => cut a) valid cap
  intro a _
  apply List.pairwise_map.mpr
  apply (queue_order hw pos a).imp
  intro i j h
  change s j ≤ s i
  unfold higher at h
  grind

end Diminishing.Bridge
