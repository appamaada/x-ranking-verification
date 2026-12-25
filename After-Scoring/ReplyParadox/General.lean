import ReplyParadox.TopK

/-!
A parameter-free criterion for the first-slot swap.

In one author's base order the changed pair is p,q. The old scores are
p.adjusted and q.adjusted * d j. Only this pair changes. If an untouched
post beats *both* old awards, raising q can turn a first appearance into
a repeat. The local criterion below is exact for actual score-raising
swaps. It treats score ties via the input positions, just like TopK.
-/

namespace ReplyParadox.General
open Repair TopK

abbrev Schedule := Nat → Rat

def Proper (d : Schedule) : Prop :=
  d 0 = 1 ∧ ∀ i, 0 < d i ∧ d i ≤ 1

def slots (d : Schedule) (xs : List Post) (k : Nat) : List Award :=
  (xs.zipIdx k).map fun (p, i) => ⟨p, d i⟩

def old (d : Schedule) (xs : List Post) := slots d (ordered Post.base xs) 0

def new (d : Schedule) (xs : List Post) :=
  slots d (Swap.exchange (ordered Post.base xs)) 0

def Covered (d : Schedule) (p : Post) (as : List Post) (q : Post) (bs : List Post) :=
  ∀ a ∈ slots d as 1 ++ slots d bs (1 + as.length + 1),
    prior ⟨p,1⟩ a ∨ prior ⟨q,d (1+as.length)⟩ a

def Safe (d : Schedule) (xs : List Post) :=
  ∀ p as q bs, ordered Post.base xs = p :: (as ++ q :: bs) →
    p.adjusted < q.adjusted →
    (∀ r ∈ as, r.adjusted < q.adjusted) →
    (∀ r ∈ bs, r.adjusted ≤ q.adjusted) →
    Covered d p as q bs

/-- At every fixed cutoff the author stays represented if present, with
no more repeat appearances than before. -/
def LocalCounts (before after : List Award) : Prop :=
  ∀ g, IsCut g →
    (0 < before.countP g → 0 < after.countP g) ∧
    after.countP g - 1 ≤ before.countP g - 1

theorem slots_append (d : Schedule) (xs ys : List Post) (k : Nat) :
    slots d (xs ++ ys) k = slots d xs k ++ slots d ys (k + xs.length) := by
  simp [slots, List.zipIdx_append]

theorem slots_cons (d : Schedule) (p : Post) (xs : List Post) (k : Nat) :
    slots d (p :: xs) k = ⟨p, d k⟩ :: slots d xs (k+1) := by
  simp [slots, List.zipIdx_cons]

theorem slots_posts (d : Schedule) (xs : List Post) (k : Nat) :
    (slots d xs k).map Award.post = xs := by
  rw [slots, List.map_map]
  exact List.zipIdx_map_fst _ _

theorem old_perm (d : Schedule) (xs : List Post) :
    ((old d xs).map Award.post).Perm xs := by
  rw [old, slots_posts]
  exact List.mergeSort_perm _ _

theorem new_perm (d : Schedule) (xs : List Post) :
    ((new d xs).map Award.post).Perm xs := by
  rw [new, slots_posts]
  exact (Swap.exchange_perm _).trans (List.mergeSort_perm _ _)

theorem slots_count {d : Schedule} (hd : Proper d) (p : Post) (as : List Post)
    (q : Post) (bs : List Post) (g : Gate) :
    (slots d (p :: (as ++ q :: bs)) 0).countP g =
      (slots d as 1 ++ slots d bs (1 + as.length + 1)).countP g +
        (if g ⟨p, 1⟩ then 1 else 0) +
        (if g ⟨q, d (1 + as.length)⟩ then 1 else 0) := by
  rw [slots_cons, hd.1, Nat.zero_add, slots_append, slots_cons]
  simp only [List.countP_cons, List.countP_append]
  omega

theorem better_prior {p q : Post} (better : p.adjusted < q.adjusted)
    {t : Rat} (ht : 0 < t) : prior ⟨q, t⟩ ⟨p, t⟩ := by
  exact decide_eq_true (Or.inl (Rat.mul_lt_mul_of_pos_right better ht))

theorem discount_prior (p : Post) (hp : 0 ≤ p.adjusted) {t : Rat} (ht : t ≤ 1) :
    prior ⟨p, 1⟩ ⟨p, t⟩ := by
  have h := Rat.mul_le_mul_of_nonneg_left ht hp
  simp only [prior, Award.score]
  grind

/-- The two old awards must cover the untouched awards. This theorem uses
no monotonicity of the schedule or restriction to two post types. -/
theorem local_of_covered {d : Schedule} (hd : Proper d)
    {p q : Post} {as bs : List Post} (hp : 0 ≤ p.adjusted)
    (better : p.adjusted < q.adjusted) (h : Covered d p as q bs) :
    LocalCounts (slots d (p :: (as ++ q :: bs)) 0)
      (slots d (q :: (as ++ p :: bs)) 0) := by
  intro g hg
  rw [slots_count hd, slots_count hd]
  have front := hg _ _ (better_prior better (show (0 : Rat) < 1 by decide +kernel))
  have back := hg _ _ (better_prior better (hd.2 (1+as.length)).1)
  have pd := hg _ _ (discount_prior p hp (hd.2 (1+as.length)).2)
  have qd := hg _ _ (discount_prior q (by grind) (hd.2 (1+as.length)).2)
  have zero : ¬g ⟨p,1⟩ → ¬g ⟨q,d (1+as.length)⟩ →
      (slots d as 1 ++ slots d bs (1 + as.length + 1)).countP g = 0 := by
    intro np nq
    apply List.countP_eq_zero.mpr
    intro a ha ga
    rcases h a ha with x | x
    · exact np (hg _ _ x ga)
    · exact nq (hg _ _ x ga)
  grind

theorem local_swap {d : Schedule} (hd : Proper d) {ps : Feed}
    (valid : ∀ xs ∈ ps, Nonnegative xs ∧ Safe d xs) :
    Local (old d) (new d) ps := by
  intro xs hx g hg
  rw [old, new]
  cases ho : ordered Post.base xs with
  | nil => simp [Swap.exchange]
  | cons p rest =>
    rcases Swap.exchange_cases p rest with same | ⟨as,q,bs,rfl,changed,better,front,back⟩
    · simp [same]
    · rw [changed]
      have hp := (valid xs hx).1 p (List.mem_mergeSort.mp (by
        change p ∈ ordered Post.base xs; simp [ho]))
      have cov := (valid xs hx).2 p as q bs ho better front back
      exact local_of_covered hd hp better cov g hg

theorem top_k {d : Schedule} (hd : Proper d) {ps : Feed}
    (valid : ∀ xs ∈ ps, Nonnegative xs ∧ Safe d xs)
    (input : (ps.flatten.map Post.id).Nodup) (k : Nat) :
    distinct (old d) ps k ≤ distinct (new d) ps k := by
  have a := ids (old_perm d) ps
  have b := ids (new_perm d) ps
  apply compare_at_k (local_swap hd valid) (a.nodup_iff.mpr input) (b.nodup_iff.mpr input) _ k
  simpa only [List.length_map] using (a.trans b.symm).length_eq


/-- Stable sorting by base preserves the input-ID order on equal bases. -/
theorem stable_ids {xs : List Post} (h : xs.Pairwise (fun a b => a.id ≤ b.id)) :
    (ordered Post.base xs).Pairwise (fun a b => a.base = b.base → a.id ≤ b.id) := by
  unfold ordered
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have trans : ∀ a b c, ahead Post.base a b → ahead Post.base b c → ahead Post.base a c :=
      by simp only [ahead, decide_eq_true_eq]; grind
    have total : ∀ a b, ahead Post.base a b || ahead Post.base b a :=
      by simp only [ahead, Bool.or_eq_true, decide_eq_true_eq]; grind
    obtain ⟨as,bs,shape,tail,early⟩ := List.mergeSort_cons trans total p xs
    rw [List.pairwise_cons] at h
    specialize ih h.2
    rw [tail,List.pairwise_append] at ih
    rw [shape,List.pairwise_append,List.pairwise_cons]
    refine ⟨ih.1, ⟨?_,ih.2.1⟩, ?_⟩
    · intro r hr _
      apply h.1
      exact List.mem_mergeSort.mp (show r ∈ xs.mergeSort (ahead Post.base) by
        rw [tail]; exact List.mem_append_right _ hr)
    · intro a ha b hb tie
      rcases List.mem_cons.mp hb with rfl | hb
      · have no := early a ha
        simp [ahead,tie] at no
      · exact ih.2.2 a ha b hb tie

theorem leader_id {xs rest : List Post} {p r : Post}
    (h : xs.Pairwise (fun a b => a.id ≤ b.id))
    (ho : ordered Post.base xs = p :: rest) (hr : r ∈ rest)
    (tie : p.base = r.base) : p.id ≤ r.id := by
  have hs := stable_ids h
  rw [ho] at hs
  exact (List.pairwise_cons.mp hs).1 r hr tie

/-- Exact converse at the local, fixed-cutoff level. If an unchanged
post beats both old awards, accept down to the worse of that post and
the newly promoted winner. This gains a repeat for the author. -/
theorem covered_of_local {d : Schedule} (hd : Proper d)
    {p q : Post} {as bs : List Post} (hp : 0 ≤ p.adjusted)
    (better : p.adjusted < q.adjusted) (raise : d (1 + as.length) < 1)
    (h : LocalCounts (slots d (p :: (as ++ q :: bs)) 0)
      (slots d (q :: (as ++ p :: bs)) 0)) :
    Covered d p as q bs := by
  intro a ha
  by_cases hpa : prior ⟨p,1⟩ a
  · exact Or.inl hpa
  right
  apply Classical.byContradiction
  intro hqa
  let g : Gate := fun r => prior r a || prior r ⟨q,1⟩
  have hg : IsCut g := by
    intro x y xy gy
    rcases Bool.or_eq_true_iff.mp gy with ya | yq
    · exact Bool.or_eq_true_iff.mpr (Or.inl (transitive _ _ _ xy ya))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (transitive _ _ _ xy yq))
  have gq : g ⟨q,1⟩ := by simp [g,prior]
  have ga : g a := by simp [g,prior]
  have gp : ¬g ⟨p,1⟩ := by
    intro e
    have pq := (Bool.or_eq_true_iff.mp e).resolve_left hpa
    simp [prior, Award.score] at pq
    grind
  have gb : ¬g ⟨q, d (1+as.length)⟩ := by
    intro e
    have qq := (Bool.or_eq_true_iff.mp e).resolve_left hqa
    have lt := Rat.mul_lt_mul_of_pos_left raise (show 0 < q.adjusted by grind)
    simp only [prior, Award.score] at qq
    grind
  have nz : (slots d as 1 ++ slots d bs (1 + as.length + 1)).countP g ≠ 0 :=
    fun z => List.countP_eq_zero.mp z a ha ga
  have bad := (h g hg).2
  rw [slots_count hd, slots_count hd, ite_eq_right gp, ite_eq_right gb, ite_eq_left gq] at bad
  omega

theorem local_iff_covered {d : Schedule} (hd : Proper d)
    {p q : Post} {as bs : List Post} (hp : 0 ≤ p.adjusted)
    (better : p.adjusted < q.adjusted) (raise : d (1 + as.length) < 1) :
    LocalCounts (slots d (p :: (as ++ q :: bs)) 0)
      (slots d (q :: (as ++ p :: bs)) 0) ↔ Covered d p as q bs :=
  ⟨covered_of_local hd hp better raise, local_of_covered hd hp better⟩

/-! ## Exactly two possible individual weights

A positive, nonincreasing schedule suffices for two types. Its second
multiplier can be arbitrarily close to one, even when the lower
individual weight is zero. -/

def Binary (lo hi : Rat) (xs : List Post) : Prop :=
  ∀ r ∈ xs, 0 ≤ r.base ∧ (r.weight = lo ∨ r.weight = hi)

def Decreasing (d : Schedule) : Prop := ∀ i j, i ≤ j → d j ≤ d i

theorem slots_member {d : Schedule} {xs : List Post} {n : Nat}
    {a : Award} (ha : a ∈ slots d xs n) :
    ∃ r ∈ xs, ∃ i, n ≤ i ∧ i < n + xs.length ∧ a = ⟨r,d i⟩ := by
  obtain ⟨⟨r,k⟩,hm,rfl⟩ := List.mem_map.mp ha
  have hi := List.mem_zipIdx hm
  have hr : r ∈ xs := by rw [hi.2.2]; exact List.getElem_mem _
  exact ⟨r, hr, k, hi.1, hi.2.1, rfl⟩

theorem prior_of_base_weight {r p : Post} {dr dp : Rat} (hr : 0 ≤ r.base)
    (base : r.base ≤ p.base) (tie : p.base = r.base → p.id ≤ r.id)
    (hw : r.weight ≤ p.weight) (pw : 0 < p.weight)
    (rd : 0 ≤ dr) (pd : 0 < dp) (dd : dr ≤ dp) :
    prior ⟨p,dp⟩ ⟨r,dr⟩ := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hw hr) rd
  have h₂ := Rat.mul_le_mul_of_nonneg_left dd (Rat.mul_nonneg hr (Rat.le_of_lt pw))
  have h₃ := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right base (Rat.le_of_lt pw)) (Rat.le_of_lt pd)
  apply decide_eq_true
  simp only [Award.score, Post.adjusted]
  by_cases eq : p.base = r.base
  · grind
  · have h₄ := Rat.mul_lt_mul_of_pos_right
      (Rat.mul_lt_mul_of_pos_right (show r.base < p.base by grind) pw) pd
    grind

theorem weight_must_rise {p q : Post} (hq : 0 ≤ q.base) (hp : 0 ≤ p.weight)
    (order : q.base ≤ p.base) (better : p.adjusted < q.adjusted) :
    p.weight < q.weight := by
  apply Classical.byContradiction
  intro no
  have h₁ := Rat.mul_le_mul_of_nonneg_left (show q.weight ≤ p.weight by grind) hq
  have h₂ := Rat.mul_le_mul_of_nonneg_right order hp
  unfold Post.adjusted at better
  grind

theorem binary_safe {d : Schedule} {xs : List Post} {lo hi : Rat}
    (hd : Proper d) (mono : Decreasing d) (lo0 : 0 ≤ lo) (levels : lo ≤ hi)
    (hs : xs.Pairwise (fun a b => a.id ≤ b.id)) (bin : Binary lo hi xs) :
    Nonnegative xs ∧ Safe d xs := by
  have nn : Nonnegative xs := by
    intro r hr
    have facts := bin r hr
    exact Rat.mul_nonneg facts.1 (show 0 ≤ r.weight by grind)
  refine ⟨nn, ?_⟩
  intro p as q bs ho better front _
  have data := ordered_descending Post.base xs
  have ids := stable_ids hs
  rw [ho, List.pairwise_cons, List.pairwise_append, List.pairwise_cons] at data ids
  have valid : ∀ x ∈ p :: (as ++ q :: bs), 0 ≤ x.base ∧ (x.weight = lo ∨ x.weight = hi) := by
    rw [← ho]
    exact fun x hx => bin x (List.mem_mergeSort.mp hx)
  have vp := valid p (by simp)
  have vq := valid q (by simp)
  have p0 : 0 ≤ p.adjusted := Rat.mul_nonneg vp.1 (by grind)
  have qpos : 0 < q.adjusted := by grind
  have lt := weight_must_rise vq.1 (by grind) (data.1 q (by simp)) better
  have pw : p.weight = lo := by grind
  have qw : q.weight = hi := by grind
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r, hr, i, _, _, rfl⟩ := slots_member ha
    have vr := valid r (by simp [hr])
    have less := weight_must_rise vq.1 (by grind)
      (data.2.2.2 r hr q (by simp)) (front r hr)
    have rwgt : r.weight = lo := by grind
    by_cases pos : 0 < lo
    · left
      exact prior_of_base_weight vr.1 (data.1 r (by simp [hr]))
        (ids.1 r (by simp [hr])) (by grind) (by grind)
        (Rat.le_of_lt (hd.2 i).1) (by decide +kernel) (hd.2 i).2
    · right
      have zero : r.weight = 0 := by grind
      apply decide_eq_true
      left
      change r.adjusted * d i < q.adjusted * d (1 + as.length)
      have zr : r.adjusted = 0 := by simp [Post.adjusted, zero]
      rw [zr, Rat.zero_mul]
      exact Rat.mul_pos qpos (hd.2 _).1
  · obtain ⟨r, hr, i, lower, _, rfl⟩ := slots_member ha
    have vr := valid r (by simp [hr])
    right
    exact prior_of_base_weight vr.1 (data.2.2.1.1 r hr)
      (ids.2.2.1.1 r hr) (by grind) (by grind)
      (Rat.le_of_lt (hd.2 i).1) (hd.2 _).1 (mono _ _ (by omega))

theorem top_k_binary {d : Schedule} {ps : Feed} {lo hi : Rat}
    (hd : Proper d) (mono : Decreasing d) (lo0 : 0 ≤ lo) (levels : lo ≤ hi)
    (valid : ∀ xs ∈ ps, xs.Pairwise (fun a b => a.id ≤ b.id) ∧ Binary lo hi xs)
    (input : (ps.flatten.map Post.id).Nodup) (k : Nat) :
    distinct (old d) ps k ≤ distinct (new d) ps k :=
  top_k hd (fun xs hx => binary_safe hd mono lo0 levels (valid xs hx).1 (valid xs hx).2) input k

end ReplyParadox.General
