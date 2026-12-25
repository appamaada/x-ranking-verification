import Std

/-!
Lexicographic choice on a fixed family of matchings.

Each natural number is the stable unique ID of a tweet. The same author's
tweets may improve together. Other scores and the feasible family stay fixed.
The theorem needs only the two pairwise optimality certificates obtained by
comparing the old and new selected matchings to one another.
-/
namespace ThreadChoice.Monotone

def ahead (s : Nat → Rat) (x y : Nat) : Prop :=
  s y < s x ∨ (s x = s y ∧ x < y)

instance (s : Nat → Rat) (x y : Nat) : Decidable (ahead s x y) := by
  unfold ahead
  infer_instance

/-- At each difference in favor of the alternative there is an earlier
difference in favor of the chosen set. Thus the lexicographically first
difference, if any, favors the chosen set. -/
def Better (s : Nat → Rat) (chosen alt : List Nat) : Prop :=
  ∀ y ∈ alt, y ∉ chosen → ∃ x ∈ chosen, x ∉ alt ∧ ahead s x y

/-- One-based position in the representatives ordered by score, then ID. -/
def rank (s : Nat → Rat) (xs : List Nat) (x : Nat) :=
  1 + (xs.filter fun y => decide (ahead s y x)).length

private theorem trans {s : Nat → Rat} {x y z : Nat}
    (xy : ahead s x y) (yz : ahead s y z) : ahead s x z := by
  unfold ahead at *
  grind

/-- Highest-priority member of a nonempty finite list. -/
private theorem top (s : Nat → Rat) {xs : List Nat} (h : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, ¬ahead s y x := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    by_cases zero : ps = []
    · subst ps
      exact ⟨p, by simp, by simp [ahead]⟩
    obtain ⟨q,hq,maxq⟩ := ih zero
    by_cases hp : ahead s p q
    · refine ⟨p,by simp,?_⟩
      intro r hr hrp
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [ahead] at hrp
      · exact maxq r hr (trans hrp hp)
    · refine ⟨q,List.mem_cons_of_mem _ hq,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact maxq r hr

private theorem same_post {author : Nat → Nat} {xs : List Nat}
    (unique : (xs.map author).Nodup) {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : author x = author y) : x = y := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem] at unique
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (unique i j hi hj h eq).elim
  · subst j; rfl
  · exact (unique j i hj hi h eq.symm).elim

/-- If any new tweet enters the matching, the first entering tweet
must belong to the improving author. It beats every departing tweet
at the new scores. This uses no numerical gap or perturbation bound. -/
theorem first_entrant {author : Nat → Nat} {s t : Nat → Rat} {a : Nat}
    {xs ys : List Nat}
    (before : Better s xs ys) (after : Better t ys xs)
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, author i ≠ a → t i = s i)
    {z : Nat} (hz : z ∈ ys) (out : z ∉ xs) :
    ∃ y ∈ ys, y ∉ xs ∧ author y = a ∧
      (∀ r ∈ ys, r ∉ xs → ¬ahead t r y) ∧ (∀ r ∈ xs, r ∉ ys → ahead t y r) := by
  let diff := ys.filter fun r => decide (r ∉ xs)
  have present : z ∈ diff := by simp [diff, hz, out]
  obtain ⟨y,hy,maxy⟩ := top t (show diff ≠ [] by intro h; rw [h] at present; contradiction)
  simp only [diff, List.mem_filter, decide_eq_true_eq] at hy maxy
  have leads : ∀ r ∈ xs, r ∉ ys → ahead t y r := by
    intro r hr hr'
    obtain ⟨q,hq,hq',higher⟩ := after r hr hr'
    have mx := maxy q ⟨hq,hq'⟩
    unfold ahead at *
    grind
  refine ⟨y,hy.1,hy.2,?_,fun r hr out' => maxy r ⟨hr,out'⟩,leads⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨q,hq,hq',higher⟩ := before y hy.1 hy.2
  have ge := inc q
  have stay := fixed y no
  have rev := leads q hq hq'
  unfold ahead at higher rev
  grind

/-- Every author who was represented and improves some or all of their
own scores stays represented. Their matched tweet's score cannot fall,
and the count of higher-priority representatives cannot increase. -/
theorem representative {author : Nat → Nat} {s t : Nat → Rat} {a : Nat}
    {xs ys : List Nat} (old : (xs.map author).Nodup) (new : (ys.map author).Nodup)
    (before : Better s xs ys) (after : Better t ys xs)
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, author i ≠ a → t i = s i)
    {x : Nat} (hx : x ∈ xs) (ax : author x = a) :
    ∃ y ∈ ys, author y = a ∧ s x ≤ t y ∧ rank t ys y ≤ rank s xs x := by
  have chosen : ∃ y ∈ ys, author y = a ∧ (y = x ∨ ahead t y x) ∧
      ∀ r ∈ ys, ahead t r y → r ∈ xs := by
    by_cases keep : x ∈ ys
    · refine ⟨x,keep,ax,Or.inl rfl,?_⟩
      intro r hr _
      apply Classical.byContradiction
      intro no
      obtain ⟨y,hy,out,ay,_,_⟩ := first_entrant before after inc fixed hr no
      have eq := same_post new hy keep (ay.trans ax.symm)
      exact out (eq.symm ▸ hx)
    · obtain ⟨z,hz,out,_⟩ := after x hx keep
      obtain ⟨y,hy,_,ay,mx,leads⟩ := first_entrant before after inc fixed hz out
      exact ⟨y,hy,ay,Or.inr (leads x hx keep), fun r hr h =>
        Classical.byContradiction fun no => mx r hr no h⟩
  obtain ⟨y,hy,ay,replaces,prior⟩ := chosen
  have ge := inc x
  refine ⟨y,hy,ay,?_,?_⟩
  · unfold ahead at replaces
    grind
  · have nodup : ys.Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at new
      exact List.nodup_iff_pairwise_ne.mpr (new.imp fun h eq => h (congrArg author eq))
    apply Nat.add_le_add_left
    apply (nodup.sublist List.filter_sublist).length_le_of_subset
    intro r hr
    simp only [List.mem_filter, decide_eq_true_eq] at hr ⊢
    have oldr := prior r hr.1 hr.2
    have rx : ahead t r x := by
      rcases replaces with e | e
      · rw [← e]; exact hr.2
      · exact trans hr.2 e
    have rival : author r ≠ a := by
      intro eq
      have := same_post old oldr hx (eq.trans ax.symm)
      unfold ahead at rx
      grind
    refine ⟨oldr, ?_⟩
    have := fixed r rival
    unfold ahead at rx ⊢
    grind

/-- The order-independent rank is exactly the author's first position
when the sorted matching is followed by any list of extras. -/
theorem rank_idxOf_at_front {author : Nat → Nat} {s : Nat → Rat} {xs : List Nat}
    (sorted : xs.Pairwise (ahead s)) (nd : (xs.map author).Nodup)
    {x : Nat} (hx : x ∈ xs) (tail : List Nat) :
    rank s xs x = 1 + ((xs ++ tail).map author).idxOf (author x) := by
  rw [List.map_append, List.idxOf_append, ite_eq_left (List.mem_map_of_mem hx)]
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hx
  rw [List.pairwise_append, List.pairwise_cons] at sorted
  have keep : (pre.filter fun y => decide (ahead s y x)) = pre :=
    List.filter_eq_self.mpr fun y hy => decide_eq_true (sorted.2.2 y hy x (by simp))
  have no : ((x :: post).filter fun y => decide (ahead s y x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy yes
    have rev := of_decide_eq_true yes
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [ahead] at rev
    · have cycle := trans rev (sorted.2.1.1 y hy)
      simp [ahead] at cycle
  rw [List.map_append, List.nodup_append] at nd
  have notin : author x ∉ pre.map author :=
    fun pre' => nd.2.2 _ pre' _ (List.mem_map_of_mem (by simp)) rfl
  rw [rank, List.filter_append, keep, no, List.append_nil, List.map_append,
    List.idxOf_append, ite_eq_right notin, List.map_cons, List.idxOf_cons_self,
    List.length_map, Nat.zero_add]

end ThreadChoice.Monotone
