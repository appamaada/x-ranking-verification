import Std

/-!
For independent tweets, first sort each author's tweets by standalone
score, breaking ties by lower ID. Apply the discount for that position.
Globally sort by discounted score, then standalone score, then lower ID.
An author's best standalone tweet is always its first globally ranked
tweet. When only that author improves, the set of tweets ahead of
their first tweet can only shrink. We prove this for the actual list
returned by mergeSort followed by take, including ties and zero scores.

Protection alone needs only that the first multiplier is one and none
exceeds one. Optimality uses additional assumptions on the schedule.
-/
namespace Diminishing.Protection

abbrev Scores := Nat → Rat

/-- Stable tweet IDs are natural numbers. The list is the fixed eligible pool. -/
structure Pool where
  ids : List Nat
  author : Nat → Nat
  unique : ids.Nodup

def higher (s : Scores) (x y : Nat) : Prop :=
  s y < s x ∨ (s x = s y ∧ x < y)

instance (s : Scores) (x y : Nat) : Decidable (higher s x y) := by
  unfold higher
  infer_instance

/-- Zero-based rank for the discount, computed after individual adjustments. -/
def slot (b : Pool) (s : Scores) (x : Nat) : Nat :=
  (b.ids.filter fun y => decide (b.author y = b.author x ∧ higher s y x)).length

def adjusted (b : Pool) (w s : Scores) (x : Nat) : Rat :=
  s x * w (slot b s x)

def ahead (d s : Scores) (x y : Nat) : Prop :=
  d y < d x ∨ (d x = d y ∧ higher s x y)

instance (d s : Scores) (x y : Nat) : Decidable (ahead d s x y) := by
  unfold ahead
  infer_instance

def ordered (b : Pool) (w s : Scores) : List Nat :=
  b.ids.mergeSort fun x y => decide (x = y ∨ ahead (adjusted b w s) s x y)

def page (b : Pool) (w s : Scores) (k : Nat) : List Nat :=
  (ordered b w s).take k

theorem ordered_perm (b : Pool) (w s : Scores) : (ordered b w s).Perm b.ids :=
  List.mergeSort_perm _ _

private theorem lexTrans (d s : Scores) (x y z : Nat)
    (xy : x = y ∨ ahead d s x y) (yz : y = z ∨ ahead d s y z) :
    x = z ∨ ahead d s x z := by
  unfold ahead higher at *
  grind

private theorem lexTotal (d s : Scores) (x y : Nat) :
    (x = y ∨ ahead d s x y) ∨ (y = x ∨ ahead d s y x) := by
  unfold ahead higher
  grind

theorem ordered_sorted (b : Pool) (w s : Scores) :
    (ordered b w s).Pairwise (ahead (adjusted b w s) s) := by
  have nd := (ordered_perm b w s).nodup_iff.mpr b.unique
  have pw : (ordered b w s).Pairwise
      (fun x y => decide (x = y ∨ ahead (adjusted b w s) s x y) = true) := by
    apply List.pairwise_mergeSort
    · simp only [decide_eq_true_eq]
      exact lexTrans _ _
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact lexTotal _ _
  rw [List.nodup_iff_pairwise_ne] at nd
  exact (pw.and nd).imp fun h => (of_decide_eq_true h.1).resolve_left h.2

def Leader (b : Pool) (s : Scores) (a x : Nat) : Prop :=
  x ∈ b.ids ∧ b.author x = a ∧ ∀ y ∈ b.ids, b.author y = a → ¬higher s y x

private theorem highest (s : Scores) {xs : List Nat} (h : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, ¬higher s y x := by
  induction xs with
  | nil => contradiction
  | cons u us ih =>
    by_cases nil : us = []
    · subst us
      exact ⟨u, by simp, by simp [higher]⟩
    obtain ⟨v,mv,best⟩ := ih nil
    by_cases uv : higher s u v
    · refine ⟨u,by simp,?_⟩
      intro y my yu
      rcases List.mem_cons.mp my with rfl | m
      · simp [higher] at yu
      · apply best y m
        unfold higher at yu uv ⊢
        grind
    · refine ⟨v,List.mem_cons_of_mem u mv,?_⟩
      intro y my
      rcases List.mem_cons.mp my with rfl | m
      · exact uv
      · exact best y m

theorem leader_exists {b : Pool} {a : Nat} (s : Scores)
    (present : a ∈ b.ids.map b.author) : ∃ x, Leader b s a x := by
  let own := b.ids.filter fun i => decide (b.author i = a)
  obtain ⟨i,hi,ai⟩ := List.mem_map.mp present
  have inside : i ∈ own := by simp [own,hi,ai]
  obtain ⟨x,hx,maxx⟩ := highest s (List.ne_nil_of_mem inside)
  simp only [own,List.mem_filter,decide_eq_true_eq] at hx maxx
  exact ⟨x,hx.1,hx.2,fun y hy ay => maxx y ⟨hy,ay⟩⟩

variable {b : Pool} {s t w : Scores} {a x y k : Nat}

theorem leader_full (first : w 0 = 1) (lead : Leader b s a x) :
    adjusted b w s x = s x := by
  have nil : (b.ids.filter fun y => decide (b.author y = b.author x ∧ higher s y x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy yes
    obtain ⟨ay,prior⟩ := of_decide_eq_true yes
    exact lead.2.2 y hy (ay.trans lead.2.1) prior
  rw [adjusted,slot,nil,List.length_nil,first,Rat.mul_one]

theorem outsider (first : w 0 = 1) (bound : ∀ i, w i ≤ 1) (pos : ∀ i ∈ b.ids, 0 ≤ s i)
    (lead : Leader b s a x) (hy : y ∈ b.ids) (prior : ahead (adjusted b w s) s y x) :
    b.author y ≠ a := by
  intro ay
  have top := lead.2.2 y hy ay
  have reduced : adjusted b w s y ≤ s y := by
    simpa [adjusted] using Rat.mul_le_mul_of_nonneg_left (bound (slot b s y)) (pos y hy)
  unfold ahead at prior
  rw [leader_full first lead] at prior
  unfold higher at prior top
  grind

private theorem unchanged (fixed : ∀ i ∈ b.ids, b.author i ≠ a → t i = s i)
    (hy : y ∈ b.ids) (ay : b.author y ≠ a) :
    adjusted b w t y = adjusted b w s y := by
  have eq : slot b t y = slot b s y := by
    unfold slot
    congr 1
    apply List.filter_congr
    intro i hi
    by_cases same : b.author i = b.author y
    · have ai : b.author i ≠ a := same ▸ ay
      simp only [higher,fixed i hi ai,fixed y hy ay]
      rfl
    · simp [same]
  rw [adjusted,adjusted,eq,fixed y hy ay]

/-- Every rival that precedes the new leader already preceded the old one.
The rival's own discount did not change. -/
theorem predecessors (first : w 0 = 1) (bound : ∀ i, w i ≤ 1)
    (pos : ∀ i ∈ b.ids, 0 ≤ t i)
    (inc : ∀ i ∈ b.ids, s i ≤ t i) (fixed : ∀ i ∈ b.ids, b.author i ≠ a → t i = s i)
    (old : Leader b s a x) (new : Leader b t a y) :
    (b.ids.filter fun i => decide (ahead (adjusted b w t) t i y)) ⊆
    (b.ids.filter fun i => decide (ahead (adjusted b w s) s i x)) := by
  intro i hi
  simp only [List.mem_filter,decide_eq_true_eq] at hi ⊢
  obtain ⟨mem,prior⟩ := hi
  have ai := outsider first bound pos new mem prior
  have gain := inc x old.1
  have top := new.2.2 x old.1 old.2.1
  refine ⟨mem,?_⟩
  unfold ahead at prior ⊢
  rw [leader_full first new,unchanged fixed mem ai] at prior
  rw [leader_full first old]
  unfold higher at top prior ⊢
  rw [fixed i mem ai] at prior
  grind


/-- Number of tweets before a particular ID in the full ranking. -/
def before (b : Pool) (w s : Scores) (x : Nat) :=
  (b.ids.filter fun i => decide (ahead (adjusted b w s) s i x)).length

private theorem asymm {d : Scores} (h : ahead d s x y) : ¬ahead d s y x := by
  unfold ahead higher at *
  grind

/-- At every cutoff the count test is exact. When the author is visible,
the leader is visible and the count equals the actual returned index. -/
theorem cutoff (first : w 0 = 1) (bound : ∀ i, w i ≤ 1) (pos : ∀ i ∈ b.ids, 0 ≤ s i)
    (lead : Leader b s a x) (k : Nat) :
    (a ∈ (page b w s k).map b.author ↔ before b w s x < k) ∧
    (before b w s x < k → x ∈ page b w s k ∧
      ((page b w s k).map b.author).idxOf a = before b w s x) := by
  have perm := ordered_perm b w s
  have sorted := ordered_sorted b w s
  obtain ⟨pre,post,split⟩ := List.mem_iff_append.mp (perm.mem_iff.mpr lead.1)
  rw [split] at perm sorted
  rw [List.pairwise_append,List.pairwise_cons] at sorted
  have earlier : ∀ i ∈ pre, ahead (adjusted b w s) s i x :=
    fun i hi => sorted.2.2 i hi x (by simp)
  have no : a ∉ pre.map b.author := by
    intro h
    obtain ⟨i,hi,ai⟩ := List.mem_map.mp h
    exact outsider first bound pos lead (perm.subset (List.mem_append_left _ hi)) (earlier i hi) ai
  have eq : before b w s x = pre.length := by
    let goesFirst := fun i => decide (ahead (adjusted b w s) s i x)
    have all : pre.filter goesFirst = pre :=
      List.filter_eq_self.mpr fun i hi => decide_eq_true (earlier i hi)
    have none : (x :: post).filter goesFirst = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi yes
      have prior := of_decide_eq_true yes
      rcases List.mem_cons.mp hi with rfl | m
      · exact asymm prior prior
      · exact asymm prior (sorted.2.1.1 i m)
    change (b.ids.filter goesFirst).length = pre.length
    rw [← (perm.filter goesFirst).length_eq,List.filter_append,all,none,List.append_nil]
  rw [page,split,eq]
  by_cases kpre : pre.length < k
  · have dif : k - pre.length = (k - pre.length - 1) + 1 := by omega
    rw [List.take_append,List.take_of_length_le (Nat.le_of_lt kpre),dif,List.take_succ_cons]
    simp [lead.2.1,kpre,List.idxOf_append,no]
  · rw [List.take_append_of_le_length (Nat.le_of_not_gt kpre),List.map_take]
    have absent : a ∉ (pre.map b.author).take k := fun h => no (List.mem_of_mem_take h)
    simp [kpre,absent]

private theorem page_subset (b : Pool) (w s : Scores) (k : Nat) :
    page b w s k ⊆ b.ids :=
  fun _ h => (ordered_perm b w s).subset (List.mem_of_mem_take h)

/-- An improvement to any subset of one author's scores cannot remove
that author, push their first occurrence down the page, or reduce their
best displayed standalone score. The new leader need not be the old one.
The displayed new leader actually weakly beats *all* old tweets of this
author, including those outside the old page. -/
theorem monotone (b : Pool) (w s t : Scores) (a k : Nat)
    (first : w 0 = 1) (bound : ∀ i, w i ≤ 1)
    (pos : ∀ i ∈ b.ids, 0 ≤ s i)
    (inc : ∀ i ∈ b.ids, s i ≤ t i) (fixed : ∀ i ∈ b.ids, b.author i ≠ a → t i = s i)
    (was : a ∈ (page b w s k).map b.author) :
    a ∈ (page b w t k).map b.author ∧
    1 + ((page b w t k).map b.author).idxOf a ≤
      1 + ((page b w s k).map b.author).idxOf a ∧
    ∃ y ∈ page b w t k, b.author y = a ∧
      (∀ z ∈ b.ids, b.author z = a → t z ≤ t y) ∧
      (∀ z ∈ b.ids, b.author z = a → s z ≤ t y) := by
  have present : a ∈ b.ids.map b.author := by
    obtain ⟨i,hi,ai⟩ := List.mem_map.mp was
    exact List.mem_map.mpr ⟨i,page_subset b w s k hi,ai⟩
  have pos' : ∀ i ∈ b.ids, 0 ≤ t i := fun i hi => Rat.le_trans (pos i hi) (inc i hi)
  obtain ⟨x,old⟩ := leader_exists s present
  obtain ⟨y,new⟩ := leader_exists t present
  have le : before b w t y ≤ before b w s x :=
    (List.filter_sublist.nodup b.unique).length_le_of_subset
      (predecessors first bound pos' inc fixed old new)
  have prev := cutoff first bound pos old k
  have next := cutoff first bound pos' new k
  have lt := prev.1.mp was
  have lt' := Nat.lt_of_le_of_lt le lt
  obtain ⟨my,iy⟩ := next.2 lt'
  have top : ∀ z ∈ b.ids, b.author z = a → t z ≤ t y := by
    intro z hz az
    have h := new.2.2 z hz az
    unfold higher at h
    grind
  refine ⟨next.1.mpr lt',?_,y,my,new.2.1,top,
    fun z hz az => Rat.le_trans (inc z hz) (top z hz az)⟩
  rw [iy,(prev.2 lt).2]
  exact Nat.add_le_add_left le 1

end Diminishing.Protection
