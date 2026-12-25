import Proof.Pipeline

/-!
A bound on the loss from lexicographic priority. Competitors need only
achieve maximum author coverage at the cap. The sum uses standalone scores.
-/
namespace ThreadChoice

def totalScore (s : Score) (xs : Page) : Rat := (xs.map s).sum

private theorem score_cons (s : Score) (x : Nat) (xs : Page) :
    totalScore s (x :: xs) = s x + totalScore s xs := by
  simp [totalScore]

private theorem score_append (s : Score) (xs ys : Page) :
    totalScore s (xs ++ ys) = totalScore s xs + totalScore s ys := by
  simp [totalScore, List.sum_append]

private theorem score_nonneg {s : Score} {xs : Page} (hn : ∀ i ∈ xs, 0 ≤ s i) :
    0 ≤ totalScore s xs := by
  induction xs with
  | nil => simp [totalScore]
  | cons x xs ih =>
    rw [score_cons]
    exact Rat.add_nonneg (hn _ (by simp)) (ih fun i h => hn _ (List.mem_cons_of_mem _ h))

private theorem score_member {s : Score} {xs : Page} (hn : ∀ i ∈ xs, 0 ≤ s i)
    {x : Nat} (h : x ∈ xs) : s x ≤ totalScore s xs := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp h
  have p := score_nonneg (xs := pre) (s := s) fun i hi => hn _ (by simp [hi])
  have q := score_nonneg (xs := post) (s := s) fun i hi => hn _ (by simp [hi])
  rw [score_append, score_cons]
  grind

private theorem score_uniform {s : Score} {xs : Page} {u : Rat}
    (hu : ∀ x ∈ xs, s x ≤ u) : totalScore s xs ≤ (xs.length : Rat) * u := by
  induction xs with
  | nil => simp [totalScore]
  | cons x xs ih =>
    have := ih fun i h => hu _ (List.mem_cons_of_mem _ h)
    have := hu x (by simp)
    rw [score_cons, List.length_cons]
    grind

/-- Every tweet on a page of maximum coverage, including repeats by
an author, can be a representative in some maximum matching. -/
theorem mem_tier_of_coverage {b : Batch} {s : Score} {xs : Page}
    (v : Valid b xs) (c : distinct b xs b.limit = distinct b (select b s) b.limit)
    {y : Nat} (hy : y ∈ xs) : ∃ ys ∈ tier b, y ∈ ys := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hy
  let rot := y :: (pre ++ post)
  have p : (pre ++ y :: post).Perm rot := List.perm_middle
  have vr : Valid b rot := ⟨fun _ h => v.1 (p.symm.subset h),
    p.length_eq ▸ v.2.1, (p.map b.thread).nodup_iff.mp v.2.2⟩
  have m := one_each b rot vr b.limit
  rw [List.take_of_length_le vr.2.1] at m
  have sub : (firsts b.author (pre ++ y :: post)).map b.author ⊆
      (firsts b.author rot).map b.author := by
    intro a ha
    exact firsts_cover _ _ ((p.map _).subset (((firsts_sub _ _).map _).subset ha))
  have len := (firsts_unique _ _).length_le_of_subset sub
  simp only [List.length_map] at len
  rw [distinct_eq, Nat.min_eq_right (reps_match b s).1.2.1, distinct,
      List.take_of_length_le v.2.1] at c
  rw [c] at len
  refine ⟨firsts b.author rot, (tier_iff _ _).mpr ⟨m, ?_⟩, by simp [rot,firsts]⟩
  exact fun zs hz => Nat.le_trans (reps_max b s zs hz) len

/-- The selected representatives include a score at least as high as any
single tweet on any competing page of maximum coverage. -/
theorem best_preserved {b : Batch} {s : Score} {xs : Page}
    (v : Valid b xs) (c : distinct b xs b.limit = distinct b (select b s) b.limit)
    {y : Nat} (hy : y ∈ xs) : ∃ x ∈ reps b s, s y ≤ s x := by
  by_cases sel : y ∈ reps b s
  · exact ⟨y,sel,Rat.le_refl⟩
  obtain ⟨ys,hys,mem⟩ := mem_tier_of_coverage v c hy
  obtain ⟨x,hx,_,ahead⟩ := reps_opt b s ys hys y mem sel
  unfold Monotone.ahead at ahead
  exact ⟨x,hx,by grind⟩

private def Descending (s : Score) (xs : Page) := xs.Pairwise (fun i j => s j ≤ s i)

private theorem firsts_best {s : Score} {xs : Page} (key : Nat → Nat)
    (ord : Descending s xs) {x : Nat} (hx : x ∈ xs) :
    ∃ y ∈ firsts key xs, key y = key x ∧ s x ≤ s y := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [firsts]
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hx with rfl | m
    · exact ⟨_,List.mem_cons_self, rfl, Rat.le_refl⟩
    by_cases same : key y = key x
    · exact ⟨y,List.mem_cons_self,same,le _ m⟩
    obtain ⟨z,hz,eq,hi⟩ := ih tail m
    refine ⟨z,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hz,?_⟩),eq,hi⟩
    exact decide_eq_true (by rw [eq]; exact Ne.symm same)

private theorem unused_sorted (b : Batch) (s : Score) : Descending s (unused b s) := by
  apply List.Pairwise.sublist List.filter_sublist
  have ord := ranked_order s b.eligible
  exact ord.imp (by intro x y h; unfold Monotone.ahead at h; grind)

private theorem unused_covered {b : Batch} {s : Score} {x : Nat} (hx : x ∈ b.eligible)
    (un : b.thread x ∉ (reps b s).map b.thread) :
    ∃ y ∈ remaining b s, b.thread y = b.thread x ∧ s x ≤ s y :=
  firsts_best _ (unused_sorted b s)
    (List.mem_filter.mpr ⟨(ranked_perm _ _).mem_iff.mpr hx,decide_eq_true un⟩)

private theorem outside_main {xs main : Page}
    (key : Nat → Nat) (uniq : (xs.map key).Nodup)
    (big : main.length < xs.length) : ∃ i ∈ xs, key i ∉ main.map key := by
  by_cases existsUn : ∃ i ∈ xs, key i ∉ main.map key
  · exact existsUn
  have sub : xs.map key ⊆ main.map key := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact Classical.byContradiction fun h => existsUn ⟨i,hi,h⟩
  have := uniq.length_le_of_subset sub
  simp only [List.length_map] at this
  omega

/-- When the competitor has more items than the number of main threads,
charge one of its other items to the first available extra. Prefer the
same thread so all remaining items keep their witnesses in the tail. -/
private theorem remove_one {s : Score} {xs main ys : Page} {y : Nat}
    (key : Nat → Nat) (uniq : (xs.map key).Nodup)
    (big : main.length < xs.length)
    (ord : Descending s (y :: ys))
    (cover : ∀ i ∈ xs, key i ∉ main.map key →
      ∃ j ∈ y :: ys, key j = key i ∧ s i ≤ s j) :
    ∃ i ∈ xs, s i ≤ s y ∧
      (key y ∈ xs.map key → key y ∉ main.map key → key i = key y) := by
  have pay : ∀ i ∈ xs, key i ∉ main.map key → s i ≤ s y := by
    intro i hi un
    obtain ⟨j,hj,_,le⟩ := cover i hi un
    rcases List.mem_cons.mp hj with rfl | m
    · exact le
    exact Rat.le_trans le ((List.pairwise_cons.mp ord).1 _ m)
  by_cases hit : key y ∈ xs.map key ∧ key y ∉ main.map key
  · obtain ⟨i,hi,e⟩ := List.mem_map.mp hit.1
    exact ⟨i,hi,pay _ hi (by rw [e]; exact hit.2),fun _ _ => e⟩
  · obtain ⟨i,hi,un⟩ := outside_main key uniq big
    exact ⟨i,hi,pay _ hi un,fun h u => (hit ⟨h,u⟩).elim⟩

private theorem score_charge {s : Score} {xs main ys : Page} {u : Rat}
    (key : Nat → Nat) (n : Nat)
    (hu : 0 ≤ u) (bound : ∀ i ∈ xs, s i ≤ u)
    (nn : ∀ j ∈ ys.take n, 0 ≤ s j)
    (uniq : (xs.map key).Nodup) (cap : xs.length ≤ main.length + n)
    (ord : Descending s ys)
    (cover : ∀ i ∈ xs, key i ∉ main.map key →
      ∃ j ∈ ys, key j = key i ∧ s i ≤ s j) :
    totalScore s xs ≤ (main.length : Rat) * u + totalScore s (ys.take n) := by
  induction n generalizing xs ys with
  | zero =>
    simp only [Nat.add_zero] at cap
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap) hu
    have nn' := score_nonneg nn
    exact Rat.le_trans (score_uniform bound) (by grind)
  | succ n ih =>
    by_cases small : xs.length ≤ main.length
    · have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr small) hu
      have nn' := score_nonneg nn
      exact Rat.le_trans (score_uniform bound) (by grind)
    have big := Nat.lt_of_not_ge small
    cases ys with
    | nil =>
      obtain ⟨i,hi,un⟩ := outside_main key uniq big
      obtain ⟨_,contra,_⟩ := cover i hi un
      contradiction
    | cons y ys =>
      obtain ⟨i,hi,pay,hit⟩ := remove_one key uniq big ord cover
      obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hi
      let rest := pre ++ post
      have p : (pre ++ i :: post).Perm (i :: rest) := List.perm_middle
      have sub : rest ⊆ pre ++ i :: post := fun _ h => p.symm.subset (List.mem_cons_of_mem _ h)
      have th := List.nodup_cons.mp ((p.map key).nodup_iff.mp uniq)
      have tail : ∀ a ∈ rest, key a ∉ main.map key →
          ∃ j ∈ ys, key j = key a ∧ s a ≤ s j := by
        intro a ha un
        obtain ⟨j,hj,eq,le⟩ := cover a (sub ha) un
        rcases List.mem_cons.mp hj with rfl | m
        · have matchKey := hit (by rw [eq]; exact List.mem_map_of_mem (sub ha))
            (by rw [eq]; exact un)
          exact (th.1 (by rw [matchKey,eq]; exact List.mem_map_of_mem ha)).elim
        · exact ⟨j,m,eq,le⟩
      rw [List.take_succ_cons] at nn ⊢
      have len : rest.length ≤ main.length + n := by
        rw [p.length_eq,List.length_cons] at cap
        omega
      have left := ih (xs := rest) (ys := ys) (fun _ h => bound _ (sub h))
        (fun _ h => nn _ (List.mem_cons_of_mem _ h)) th.2 len (List.pairwise_cons.mp ord).2 tail
      rw [score_append,score_cons,score_cons]
      rw [show rest = pre ++ post from rfl,score_append] at left
      grind

/-- For any nonnegative upper bound on the representative scores,
the competitor can charge at most M tweets to that bound. The selected
extras pay for everything else. The bound can be the best representative
score, and only the selected extras need to be nonnegative here. -/
theorem relevance_bound {b : Batch} {s : Score} {xs : Page} {u : Rat}
    (v : Valid b xs) (c : distinct b xs b.limit = distinct b (select b s) b.limit)
    (hu : 0 ≤ u) (top : ∀ i ∈ reps b s, s i ≤ u)
    (nn : ∀ i ∈ extra b s, 0 ≤ s i) :
    totalScore s xs ≤ ((reps b s).length : Rat) * u + totalScore s (extra b s) := by
  refine score_charge (main := reps b s) (ys := remaining b s)
    b.thread (b.limit - (reps b s).length) hu ?_ nn v.2.2 ?_ ?_ ?_
  · intro i hi
    obtain ⟨j,hj,le⟩ := best_preserved v c hi
    exact Rat.le_trans le (top _ hj)
  · have := v.2.1
    omega
  · exact List.Pairwise.sublist (firsts_sub _ _) (unused_sorted b s)
  · exact fun _ h un => unused_covered (v.1 h) un

/-- With nonnegative selected scores, maximum-coverage competitors can
score at most M times the chosen page's sum, where M is the maximum
number of distinct authors. This inequality includes the empty case. -/
theorem select_ratio {b : Batch} {s : Score} {xs : Page}
    (v : Valid b xs) (c : distinct b xs b.limit = distinct b (select b s) b.limit)
    (nn : ∀ i ∈ select b s, 0 ≤ s i) :
    totalScore s xs ≤ (distinct b (select b s) b.limit : Rat) * totalScore s (select b s) := by
  have nr : ∀ i ∈ reps b s, 0 ≤ s i := fun _ h => nn _ (List.mem_append_left _ h)
  have ne : ∀ i ∈ extra b s, 0 ≤ s i := fun _ h => nn _ (List.mem_append_right _ h)
  have ns := score_nonneg nn
  rw [distinct_eq, Nat.min_eq_right (reps_match b s).1.2.1]
  cases xs with
  | nil => exact Rat.mul_nonneg Rat.natCast_nonneg ns
  | cons y ys =>
    obtain ⟨_,mem,_⟩ := best_preserved v c (List.mem_cons_self (a := y) (l := ys))
    have pos : 1 ≤ ((reps b s).length : Rat) := by
      exact Rat.natCast_le_natCast.mpr (show 1 ≤ (reps b s).length from List.length_pos_of_mem mem)
    have le := Rat.mul_le_mul_of_nonneg_right pos (score_nonneg ne)
    have bound := relevance_bound v c (score_nonneg nr) (fun _ h => score_member nr h) ne
    rw [select,score_append,Rat.mul_add]
    rw [Rat.one_mul] at le
    exact Rat.le_trans bound (Rat.add_le_add_left.mpr le)

/-- End-to-end bound, including validation and refill, stated directly
in terms of the two returned pages. Only final author coverage has to
tie. No restrictions on the competitor's ordering or policy are needed. -/
theorem run_ratio {b : Batch} {s : Score} {ok : Nat → Bool} {xs : Page}
    (v : Valid (restrict b ok) xs)
    (c : distinct b xs b.limit = distinct b (run b s ok) b.limit)
    (nn : ∀ i ∈ run b s ok, 0 ≤ s i) :
    totalScore s xs ≤ (distinct b (run b s ok) b.limit : Rat) * totalScore s (run b s ok) := by
  simp only [run_eq, show distinct b = distinct (restrict b ok) from rfl,
    show b.limit = (restrict b ok).limit from rfl] at c nn ⊢
  exact select_ratio v c nn

/-- If every selected author is different, there are no extras and
representative priority determines the entire page order. -/
theorem select_order {b : Batch} {s : Score}
    (nd : ((select b s).map b.author).Nodup) :
    (select b s).Pairwise (Monotone.ahead s) := by
  have len := reps_max b s (select b s) ⟨valid b s,nd⟩
  rw [select,List.length_append] at len
  have nil : extra b s = [] := List.length_eq_zero_iff.mp (by omega)
  rw [select,nil,List.append_nil]
  exact reps_sorted b s

/-- Descending standalone score on every fully distinct returned page.
The policy uses the tweet ID to break score ties. -/
theorem run_order {b : Batch} {s : Score} {ok : Nat → Bool}
    (nd : ((run b s ok).map b.author).Nodup) :
    (run b s ok).Pairwise (fun i j => s j ≤ s i) := by
  rw [run_eq] at nd ⊢
  have ord := select_order (b := restrict b ok) (s := s) nd
  exact ord.imp (by intro i j h; unfold Monotone.ahead at h; grind)

end ThreadChoice
