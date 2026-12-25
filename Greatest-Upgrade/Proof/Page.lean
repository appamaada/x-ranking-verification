import Proof.Priority

/-!
The actual page consists of all representatives followed by the best
eligible tweet from each unused thread, up to the cap. A competing page
may have any order, but must obey the same eligibility, cap and thread rule.
-/

namespace ThreadChoice

/-- Stable first occurrence by key, independent of how many duplicates follow. -/
def firsts (key : Nat → Nat) : Page → Page
  | [] => []
  | x :: xs => x :: (firsts key xs).filter (fun y => decide (key y ≠ key x))

theorem firsts_sub (key : Nat → Nat) (xs : Page) : (firsts key xs).Sublist xs := by
  induction xs with
  | nil => simp [firsts]
  | cons x xs ih =>
    rw [firsts]
    exact (List.filter_sublist.trans ih).cons_cons _

theorem firsts_unique (key : Nat → Nat) (xs : Page) : ((firsts key xs).map key).Nodup := by
  induction xs with
  | nil => simp [firsts]
  | cons x xs ih =>
    rw [firsts,List.map_cons,List.nodup_cons]
    refine ⟨?_,(List.filter_sublist.map _).nodup ih⟩
    intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    exact (of_decide_eq_true (List.mem_filter.mp hy).2) eq

theorem firsts_cover (key : Nat → Nat) (xs : Page) :
    xs.map key ⊆ (firsts key xs).map key := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro i hi
    rw [firsts,List.map_cons]
    by_cases same : i = key x
    · simp [same]
    · have h := ih ((List.mem_cons.mp (by simpa only [List.map_cons] using hi)).resolve_left same)
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨hy,decide_eq_true same⟩))

def unused (b : Batch) (s : Score) :=
  (ranked s b.eligible).filter (fun i => decide (b.thread i ∉ (reps b s).map b.thread))
def remaining (b : Batch) (s : Score) := firsts b.thread (unused b s)
def extra (b : Batch) (s : Score) := (remaining b s).take (b.limit - (reps b s).length)
def select (b : Batch) (s : Score) := reps b s ++ extra b s

theorem extra_ok {b : Batch} {s : Score} {y : Nat} (h : y ∈ extra b s) :
    y ∈ b.eligible ∧ b.thread y ∉ (reps b s).map b.thread := by
  have m : y ∈ remaining b s := List.mem_of_mem_take h
  have u : y ∈ unused b s := (firsts_sub _ _).subset m
  have info := List.mem_filter.mp u
  exact ⟨(ranked_perm _ _).subset info.1,of_decide_eq_true info.2⟩

theorem valid (b : Batch) (s : Score) : Valid b (select b s) := by
  have main := (reps_match b s).1
  unfold select
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with hm | ht
    · exact main.1 hm
    · exact (extra_ok ht).1
  · have := main.2.1
    rw [List.length_append,extra,List.length_take]
    omega
  · rw [List.map_append,List.nodup_append]
    refine ⟨main.2.2, ((List.take_sublist _ _).map _).nodup (firsts_unique _ _),?_⟩
    intro x hx y hy eq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (extra_ok hz).2 (eq ▸ hx)

theorem thread_cover (b : Batch) (s : Score) :
    b.eligible.map b.thread ⊆ (reps b s ++ remaining b s).map b.thread := by
  intro t ht
  rw [List.map_append,List.mem_append]
  by_cases used : t ∈ (reps b s).map b.thread
  · exact Or.inl used
  · right
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    apply firsts_cover
    exact List.mem_map_of_mem (List.mem_filter.mpr
      ⟨(ranked_perm _ _).mem_iff.mpr hx,decide_eq_true used⟩)

/-- The policy fills every place that any admissible page could fill. -/
theorem fill (b : Batch) (s : Score) (xs : Page) (h : Valid b xs) :
    xs.length ≤ (select b s).length := by
  have subset : xs.map b.thread ⊆ (reps b s ++ remaining b s).map b.thread := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact thread_cover b s (List.mem_map_of_mem (h.1 hx))
  have n := h.2.2.length_le_of_subset subset
  have m := h.2.1
  simp only [List.length_map,List.length_append] at n
  rw [select,List.length_append,extra,List.length_take]
  omega

def distinct (b : Batch) (xs : Page) (k : Nat) :=
  (firsts b.author (xs.take k)).length

theorem one_each (b : Batch) (xs : Page) (h : Valid b xs) (k : Nat) :
    Match b (firsts b.author (xs.take k)) := by
  have sub := (firsts_sub b.author (xs.take k)).trans (List.take_sublist k xs)
  refine ⟨⟨fun _ h' => h.1 (sub.subset h'), Nat.le_trans sub.length_le h.2.1,
    (sub.map _).nodup h.2.2⟩,firsts_unique _ _⟩

theorem distinct_upper (b : Batch) (s : Score) (xs : Page) (h : Valid b xs) (k : Nat) :
    distinct b xs k ≤ min k (reps b s).length := by
  have cap := (firsts_sub b.author (xs.take k)).length_le
  rw [List.length_take] at cap
  have m := reps_max b s _ (one_each b xs h k)
  unfold distinct
  omega

theorem distinct_eq (b : Batch) (s : Score) (k : Nat) :
    distinct b (select b s) k = min k (reps b s).length := by
  apply Nat.le_antisymm (distinct_upper b s _ (valid b s) k)
  have sub : ((reps b s).take k).Sublist ((select b s).take k) := by
    rw [select,List.take_append]
    exact List.sublist_append_left _ _
  have unique := ((List.take_sublist k (reps b s)).map b.author).nodup (reps_match b s).2
  have all := unique.length_le_of_subset
    (show ((reps b s).take k).map b.author ⊆
        (firsts b.author ((select b s).take k)).map b.author from fun _ h =>
          firsts_cover _ _ ((sub.map _).subset h))
  simpa only [List.length_map,List.length_take,distinct] using all

/-- Every prefix contains at least as many distinct authors as that prefix
of every admissible competing page, including any previous policy. -/
theorem every_prefix (b : Batch) (s : Score) (xs : Page) (h : Valid b xs) (k : Nat) :
    distinct b xs k ≤ distinct b (select b s) k := by
  rw [distinct_eq]
  exact distinct_upper _ _ _ h _

theorem no_new_author {b : Batch} {s : Score} {y : Nat} (hy : y ∈ extra b s) :
    b.author y ∈ (reps b s).map b.author := by
  have data := extra_ok hy
  have hl := List.length_pos_of_mem hy
  rw [extra,List.length_take] at hl
  by_cases rep : b.author y ∈ (reps b s).map b.author
  · exact rep
  · have main := reps_match b s
    have bigger : Match b (y :: reps b s) := by
      refine ⟨⟨List.cons_subset.mpr ⟨data.1,main.1.1⟩,?_,?_⟩,?_⟩
      · rw [List.length_cons]; omega
      · exact List.nodup_cons.mpr ⟨data.2,main.1.2.2⟩
      · exact List.nodup_cons.mpr ⟨rep,main.2⟩
    have := reps_max b s _ bigger
    rw [List.length_cons] at this
    omega

end ThreadChoice
