import ReplyParadox.Bound
import ReplyParadox.Swap

/-!
For any number of authors and any cutoff k, compare the number of authors
represented. Each inner list is exactly one author's candidates. Post.id
is the original input position, globally unique and used for score ties.

At a fixed cutoff, count one seat for each author who appears, and count
additional seats as repeats. The narrow exchange raises or preserves the
first score, and only reduces a secondary score. We then compare two
different cutoffs that each select k posts.
-/

namespace ReplyParadox.TopK
open Repair

abbrev Feed := List (List Post)
abbrev Rule := List Post → List Award
abbrev Gate := Award → Bool

def prior (x y : Award) : Bool :=
  decide (x.score > y.score ∨ (x.score = y.score ∧ x.post.id ≤ y.post.id))

theorem transitive (x y z : Award) (h : prior x y) (g : prior y z) : prior x z := by
  simp only [prior, decide_eq_true_eq] at *
  grind

theorem total (x y : Award) : (prior x y || prior y x) = true := by
  simp only [prior, Bool.or_eq_true, decide_eq_true_eq]
  grind

def IsCut (g : Gate) := ∀ x y, prior x y → g y → g x

def cut (k : Nat) (xs : List Award) : Gate := fun a =>
  ((xs.mergeSort prior).take k).any (prior a)

theorem isCut (k : Nat) (xs : List Award) : IsCut (cut k xs) := by
  intro x y xy hy
  obtain ⟨z, hz, yz⟩ := List.any_eq_true.mp hy
  exact List.any_eq_true.mpr ⟨z, hz, transitive x y z xy yz⟩

theorem nested {g h : Gate} (hg : IsCut g) (hh : IsCut h) :
    (∀ x, g x → h x) ∨ (∀ x, h x → g x) := by
  by_cases sub : ∀ x, g x → h x
  · exact Or.inl sub
  right
  simp only [Classical.not_forall] at sub
  obtain ⟨a, ga, ha⟩ := sub
  intro b hb
  rcases Bool.or_eq_true_iff.mp (total a b) with ab | ba
  · exact (ha (hh a b ab hb)).elim
  · exact hg b a ba ga

def unique (xs : List Award) := (xs.map (·.post.id)).Nodup

/-- Our score cutoff selects exactly the first k entries of the global
sort, including when many scores tie, when k = 0 or when k is too large. -/
theorem cut_exact (xs : List Award) (k : Nat) (hu : unique xs) :
    (xs.mergeSort prior).filter (cut k xs) = (xs.mergeSort prior).take k := by
  let ys := xs.mergeSort prior
  have hp : ys.Pairwise (fun a b => prior a b = true) :=
    List.pairwise_mergeSort transitive total xs
  have hn : (ys.map (·.post.id)).Nodup :=
    ((List.mergeSort_perm xs prior).map (fun (a : Award) => a.post.id)).nodup_iff.mpr hu
  have eq := List.take_append_drop k ys
  rw [← eq, List.pairwise_append] at hp
  rw [← eq, List.map_append, List.nodup_append] at hn
  have keep : (ys.take k).filter (cut k xs) = ys.take k := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact List.any_eq_true.mpr ⟨x, hx, by simp [prior]⟩
  have discard : (ys.drop k).filter (cut k xs) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx h
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp h
    have hyx := hp.2.2 y hy x hx
    have neq : y.post.id ≠ x.post.id :=
      hn.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_map_of_mem hx)
    simp only [prior, decide_eq_true_eq] at hxy hyx
    grind
  calc
    _ = (ys.take k ++ ys.drop k).filter (cut k xs) := by rw [eq]
    _ = _ := by rw [List.filter_append, keep, discard, List.append_nil]

def pool (f : Rule) (ps : Feed) := (ps.map f).flatten
def seats (f : Rule) (ps : Feed) (g : Gate) := (pool f ps).countP g
def authors (f : Rule) (ps : Feed) (g : Gate) :=
  ps.countP (fun ps => decide (0 < (f ps).countP g))

def distinct (f : Rule) (ps : Feed) (k : Nat) :=
  authors f ps (cut k (pool f ps))

theorem cut_size (f : Rule) (ps : Feed) (k : Nat) (hu : unique (pool f ps)) :
    seats f ps (cut k (pool f ps)) = min k (pool f ps).length := by
  unfold seats
  rw [← (List.mergeSort_perm (pool f ps) prior).countP_eq,
    List.countP_eq_length_filter, cut_exact _ _ hu, List.length_take,
    (List.mergeSort_perm (pool f ps) prior).length_eq]

/-- At any *fixed* score cutoff, represented authors cannot disappear and
the number of extra posts by an individual author cannot increase. -/
def Local (old new : Rule) (ps : Feed) :=
  ∀ xs ∈ ps, ∀ g, IsCut g →
    (0 < (old xs).countP g → 0 < (new xs).countP g) ∧
    (new xs).countP g - 1 ≤ (old xs).countP g - 1

theorem repeat_bound {old new : Rule} {ps : Feed} (localRule : Local old new ps)
    {g h : Gate} (gh : ∀ x, h x → g x) (hg : IsCut g) :
    seats new ps h + authors old ps g ≤ seats old ps g + authors new ps h := by
  induction ps with
  | nil => simp [seats, pool, authors]
  | cons xs ps ih =>
    have step := (localRule xs (by simp) g hg).2
    have sub : (new xs).countP h ≤ (new xs).countP g :=
      List.countP_mono_left (fun x _ => gh x)
    have tail := ih (fun ys hy => localRule ys (List.mem_cons_of_mem _ hy))
    simp only [seats, pool, authors, List.map_cons, List.flatten_cons,
      List.countP_append, List.countP_cons, decide_eq_true_eq] at tail ⊢
    split <;> split <;> omega

theorem compare_at_k {old new : Rule} {ps : Feed} (localRule : Local old new ps)
    (hu : unique (pool old ps)) (hv : unique (pool new ps))
    (len : (pool old ps).length = (pool new ps).length) (k : Nat) :
    distinct old ps k ≤ distinct new ps k := by
  unfold distinct
  rcases nested (isCut k (pool old ps)) (isCut k (pool new ps)) with weak | strong
  · apply List.countP_mono_left
    intro xs hx
    simp only [decide_eq_true_eq]
    intro hold
    exact Nat.lt_of_lt_of_le ((localRule xs hx _ (isCut k _)).1 hold)
      (List.countP_mono_left (fun x _ => weak x))
  · have h := repeat_bound localRule strong (isCut k _)
    rw [cut_size _ _ _ hu, cut_size _ _ _ hv, len] at h
    exact Nat.le_of_add_le_add_left h

/-- Awards for a consecutive segment, starting at diversity index k. -/
def grants (xs : List Post) (k : Nat) : List Award :=
  (xs.zipIdx k).map fun (p, i) => ⟨p, factor i⟩

theorem grants_append (xs ys : List Post) (k : Nat) :
    grants (xs ++ ys) k = grants xs k ++ grants ys (k + xs.length) := by
  simp [grants, List.zipIdx_append]

theorem grants_cons (p : Post) (xs : List Post) (k : Nat) :
    grants (p :: xs) k = ⟨p, factor k⟩ :: grants xs (k+1) := by
  simp [grants, List.zipIdx_cons]

theorem better_slot {p q : Post} (better : p.adjusted < q.adjusted)
    {g : Gate} (hg : IsCut g) (k : Nat) :
    g ⟨p, factor k⟩ → g ⟨q, factor k⟩ := by
  intro hp
  apply hg _ _ _ hp
  simp only [prior, Award.score]
  have floor := factor_floor k
  have pos : 0 < factor k := by grind
  exact decide_eq_true (Or.inl (Rat.mul_lt_mul_of_pos_right better pos))

theorem secondary_count {p q : Post} (better : p.adjusted < q.adjusted)
    {g : Gate} (hg : IsCut g) (as bs : List Post) :
    (grants (as ++ p :: bs) 1).countP g ≤ (grants (as ++ q :: bs) 1).countP g := by
  have move := better_slot better hg (1+as.length)
  simp only [grants_append, grants_cons, List.countP_append, List.countP_cons]
  split <;> split <;> grind

theorem no_tail {xs rest : List Post} {p : Post} {g : Gate} (hg : IsCut g)
    (valid : Standard xs) (ho : ordered Post.base xs = p :: rest)
    (pos : 0 < p.base) (reject : ¬g ⟨p, 1⟩) :
    (grants rest 1).countP g = 0 := by
  apply List.countP_eq_zero.mpr
  intro a ha ga
  obtain ⟨⟨r,k⟩,hm,rfl⟩ := List.mem_map.mp ha
  have hi := List.mem_zipIdx hm
  have hr : r ∈ rest := by rw [hi.2.2]; exact List.getElem_mem _
  have lt := Swap.original_leader_strict valid ho hr hi.1 pos
  apply reject
  apply hg _ _ _ ga
  simp only [prior, decide_eq_true_eq, Award.score, Rat.mul_one]
  exact Or.inl lt

/-- The promoted post need only be strictly stronger than the old leader.
This admits any tie-breaker among challengers, and permits skipping a swap. -/
def StrictExchange (f : Rule) :=
  ∀ xs, f xs = original xs ∨ ∃ (p : Post) (as : List Post) (q : Post) (bs : List Post),
    ordered Post.base xs = p :: (as ++ q :: bs) ∧
    f xs = grants (q :: (as ++ p :: bs)) 0 ∧ p.adjusted < q.adjusted

theorem swap_is_strict : StrictExchange Swap.score := by
  intro xs
  cases ho : ordered Post.base xs with
  | nil => left; simp [Swap.score, original, assign, ho, Swap.exchange]
  | cons p rest =>
    rcases Swap.exchange_cases p rest with same | ⟨as,q,bs,rfl,changed,better,_,_⟩
    · left; simp [Swap.score, original, assign, ho, same]
    · exact Or.inr ⟨p,as,q,bs,rfl,by rw [Swap.score,ho,changed]; rfl,better⟩

theorem strict_preserves {f : Rule} (rule : StrictExchange f) (xs : List Post) :
    ((f xs).map Award.post).Perm xs := by
  rcases rule xs with same | ⟨p,as,q,bs,ho,changed,_⟩
  · rw [same]; exact Repair.preserves_candidates Post.base xs
  · rw [changed, grants, List.map_map]
    change (((q :: (as ++ p :: bs)).zipIdx 0).map Prod.fst).Perm xs
    rw [List.zipIdx_map_fst]
    apply List.Perm.trans _ (show (ordered Post.base xs).Perm xs from List.mergeSort_perm _ _)
    rw [ho]
    exact (List.perm_middle.cons q).trans
      ((List.Perm.swap p q _).trans (List.perm_middle.symm.cons p))

theorem local_swap {f : Rule} (rule : StrictExchange f)
    {ps : Feed} (valid : ∀ xs ∈ ps, Standard xs) :
    Local original f ps := by
  intro xs hx g hg
  rcases rule xs with same | ⟨p,as,q,bs,ho,changed,better⟩
  · simp [same]
  · have before : original xs = grants (p :: (as ++ q :: bs)) 0 := by
      rw [original, assign, ho]; rfl
    rw [before, changed]
    have pos := Swap.leader_positive (valid xs hx) ho (q := q) (by simp) better
    have front := better_slot better hg 0
    rw [factor_zero] at front
    have tail := secondary_count better hg as bs
    rw [grants_cons, grants_cons, Nat.zero_add, factor_zero, List.countP_cons, List.countP_cons]
    by_cases keep : g ⟨p, 1⟩
    · rw [ite_eq_left keep, ite_eq_left (front keep)]
      omega
    · have zero := no_tail hg (valid xs hx) ho pos keep
      rw [ite_eq_right keep]
      split <;> omega

theorem ids {f : Rule} (preserve : ∀ xs, ((f xs).map Award.post).Perm xs) (ps : Feed) :
    ((pool f ps).map (fun a => a.post.id)).Perm (ps.flatten.map Post.id) := by
  induction ps with
  | nil => simp [pool]
  | cons xs ps ih =>
    have step := (preserve xs).map Post.id
    rw [List.map_map] at step
    simp only [pool, List.map_cons, List.flatten_cons, List.map_append]
    exact step.append ih

/-- For any fixed feed, at every prefix length, the first-slot swap
shows at least as many different authors as the published rule. -/
theorem top_k_for {f : Rule} (rule : StrictExchange f) {ps : Feed} (valid : ∀ xs ∈ ps, Standard xs)
    (input : (ps.flatten.map Post.id).Nodup) (k : Nat) :
    distinct original ps k ≤ distinct f ps k := by
  have a := ids (f := original) (Repair.preserves_candidates Post.base) ps
  have b := ids (strict_preserves rule) ps
  apply compare_at_k (local_swap rule valid) (a.nodup_iff.mpr input) (b.nodup_iff.mpr input) _ k
  simpa only [List.length_map] using (a.trans b.symm).length_eq

theorem top_k {ps : Feed} (valid : ∀ xs ∈ ps, Standard xs)
    (input : (ps.flatten.map Post.id).Nodup) (k : Nat) :
    distinct original ps k ≤ distinct Swap.score ps k :=
  top_k_for swap_is_strict valid input k

end ReplyParadox.TopK
