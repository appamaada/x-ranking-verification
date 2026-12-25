import ReplyParadox.General

/-!
Sharp criterion for first-slot swaps, before later filters.
All arithmetic is exact. W is any allowed set of nonnegative weights.
The universal statement quantifies over all finite feeds and all cutoffs.
-/
namespace ReplyParadox.Sharp
open Repair TopK General

abbrev Weights := Rat → Prop

def Allowed (W : Weights) (xs : List Post) :=
  xs.Pairwise (fun a b => a.id ≤ b.id) ∧ ∀ p ∈ xs, 0 ≤ p.base ∧ W p.weight

def Holds (d : Schedule) (W : Weights) :=
  ∀ ps : Feed, (∀ xs ∈ ps, Allowed W xs) → (ps.flatten.map Post.id).Nodup →
  ∀ k, distinct (old d) ps k ≤ distinct (new d) ps k

/-- Only weights strictly below another available weight matter here. -/
def Gap (d : Schedule) (W : Weights) :=
  ∀ l m u : Rat, W l → W m → W u → m < u → m * d 1 ≤ l

def Falling (d : Schedule) :=
  ∀ i j : Nat, 1 ≤ i → i < j → d j < d i

theorem sufficient {d : Schedule} {W : Weights}
    (hd : Proper d) (fall : Falling d) (nonneg : ∀ w, W w → 0 ≤ w)
    (gap : Gap d W) : Holds d W := by
  intro ps valid unique k
  apply General.top_k hd _ unique k
  intro xs hxs
  obtain ⟨stable, data⟩ := valid xs hxs
  have good : Nonnegative xs := by
    intro x hx
    exact Rat.mul_nonneg (data x hx).1 (nonneg _ (data x hx).2)
  refine ⟨good, ?_⟩
  intro p as q bs ho better front back
  have take : ∀ t ∈ p :: (as ++ q :: bs), t ∈ xs := by
    intro t ht
    exact List.mem_mergeSort.mp (show t ∈ ordered Post.base xs from by rw [ho]; exact ht)
  have hp := take p (by simp)
  have hq := take q (by simp)
  have hp0 := good p hp
  have pos : 0 < q.adjusted := by grind
  have base := ordered_descending Post.base xs
  have ties := stable_ids stable
  rw [ho, List.pairwise_cons] at base ties
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨⟨r,i⟩, hi, rfl⟩ := List.mem_map.mp h
    obtain ⟨start, _, eq⟩ := List.mem_zipIdx hi
    have hr : r ∈ as := by rw [eq]; exact List.getElem_mem _
    have hr' := take r (by simp [hr])
    have br := (data r hr').1
    have pge := base.1 r (by simp [hr])
    have tid := ties.1 r (by simp [hr])
    have rge := (List.pairwise_append.mp base.2).2.2 r hr q (by simp)
    have less := front r hr
    have wr : r.weight < q.weight := by
      have u := Rat.mul_le_mul_of_nonneg_right rge (nonneg _ (data q hq).2)
      change r.base * r.weight < q.base * q.weight at less
      exact Rat.lt_of_mul_lt_mul_left (by grind) br
    have gap' := gap _ _ _ (data p hp).2 (data r hr').2 (data q hq).2 wr
    have di : d i ≤ d 1 := by
      rcases Nat.eq_or_lt_of_le start with h | h
      · rw [h]; exact Rat.le_refl
      · exact Rat.le_of_lt (fall 1 i (by decide) h)
    have step := Rat.mul_le_mul_of_nonneg_left di (nonneg _ (data r hr').2)
    have bound := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans step gap') br
    rw [← Rat.mul_assoc] at bound
    by_cases pp : 0 < p.weight
    · left
      have lt : r.base < p.base → r.base * p.weight < p.base * p.weight :=
        fun h => Rat.mul_lt_mul_of_pos_right h pp
      simp only [prior, Award.score, Post.adjusted, Rat.mul_one, decide_eq_true_eq]
      grind
    · right
      have upper := Rat.mul_le_mul_of_nonneg_left (show p.weight ≤ 0 by grind) br
      have positive := Rat.mul_pos pos (hd.2 (1+as.length)).1
      simp only [prior, Award.score]
      change r.adjusted * d i ≤ r.base * p.weight at bound
      grind
  · right
    obtain ⟨⟨r,i⟩, hi, rfl⟩ := List.mem_map.mp h
    obtain ⟨start, _, eq⟩ := List.mem_zipIdx hi
    have hr : r ∈ bs := by rw [eq]; exact List.getElem_mem _
    have step := Rat.mul_le_mul_of_nonneg_right (back r hr) (Rat.le_of_lt (hd.2 i).1)
    have strict := Rat.mul_lt_mul_of_pos_left (fall (1 + as.length) i (by omega) start) pos
    simp only [prior, Award.score]
    grind

/-- Two winners above both other posts determine every size-two score cut. -/
private theorem four_cut {a b c t : Award} {g : Gate} (hg : IsCut g)
    (n : [a,b,c,t].countP g = 2)
    (ba : a.score < b.score) (bc : c.score < b.score)
    (ta : a.score < t.score) (tc : c.score < t.score) : g b ∧ g t ∧ ¬g a ∧ ¬g c := by
  have u := hg b a (decide_eq_true (Or.inl ba))
  have v := hg b c (decide_eq_true (Or.inl bc))
  have w := hg t a (decide_eq_true (Or.inl ta))
  have z := hg t c (decide_eq_true (Or.inl tc))
  simp only [List.countP_cons, List.countP_nil] at n
  grind

/-- Two qualifying posts are by different authors before the swap.
Afterwards both are by the same author. -/
private theorem loses {d : Schedule} {xs ys : List Post}
    (hu : (([xs,ys] : Feed).flatten.map Post.id).Nodup)
    {p r q t a b : Award}
    (before : old d xs = [p,r,q]) (other : old d ys = [t])
    (after : new d xs = [a,r,b]) (same : new d ys = [t])
    (pr : p.score < r.score) (qr : q.score < r.score)
    (tr : t.score = r.score) (rt : r.post.id ≤ t.post.id)
    (ar : r.score < a.score) :
    distinct (old d) [xs,ys] 2 = 2 ∧ distinct (new d) [xs,ys] 2 = 1 := by
  have size := cut_size (old d) [xs,ys] 2 ((ids (old_perm d) _).nodup_iff.mpr hu)
  have size' := cut_size (new d) [xs,ys] 2 ((ids (new_perm d) _).nodup_iff.mpr hu)
  let g := cut 2 (pool (old d) [xs,ys])
  let h := cut 2 (pool (new d) [xs,ys])
  change (pool (old d) [xs,ys]).countP g = _ at size
  change (pool (new d) [xs,ys]).countP h = _ at size'
  have orderedBefore : pool (old d) [xs,ys] = [p,r,q,t] := by simp [pool, before, other]
  have orderedAfter : pool (new d) [xs,ys] = [a,r,b,t] := by simp [pool, after, same]
  have n : [p,r,q,t].countP g = 2 := by
    exact (congrArg (List.countP g) orderedBefore.symm).trans
      (size.trans (by rw [orderedBefore]; rfl))
  have m : [a,r,b,t].countP h = 2 := by
    exact (congrArg (List.countP h) orderedAfter.symm).trans
      (size'.trans (by rw [orderedAfter]; rfl))
  have hg : IsCut g := isCut 2 _
  have hh : IsCut h := isCut 2 _
  have good := four_cut hg n pr qr (by grind) (by grind)
  have ha := hh a t (decide_eq_true (Or.inl (by show t.score < a.score; grind)))
  have hr := hh r t (decide_eq_true (Or.inr ⟨tr.symm,rt⟩))
  have notT : ¬h t := by
    simp only [List.countP_cons, List.countP_nil] at m
    grind
  have yes : h a ∨ h r ∨ h b := by
    simp only [List.countP_cons, List.countP_nil] at m
    grind
  change authors (old d) [xs,ys] g = 2 ∧ authors (new d) [xs,ys] h = 1
  simp only [authors, List.countP_cons, List.countP_nil, before, other, after, same,
    decide_eq_true_eq]
  grind

/-- If the gap fails, three tweets by one author and one by a rival suffice.
The middle tweet just outperforms both old swap participants. The rival
ties that middle tweet but occurs later, so it wins the second slot only
before the exchange. -/
theorem witness {d : Schedule} {W : Weights}
    (hd : Proper d) (drop : d 2 < d 1)
    {l m u : Rat} (hl : W l) (hm : W m) (hu : W u)
    (lo : 0 ≤ l) (mid : m < u) (bad : l < m * d 1) :
    ∃ ps : Feed, (∀ xs ∈ ps, Allowed W xs) ∧ (ps.flatten.map Post.id).Nodup ∧
      distinct (old d) ps 2 = 2 ∧ distinct (new d) ps 2 = 1 := by
  have pos := (hd.2 1).1
  have pos' := (hd.2 2).1
  have cap := (hd.2 1).2
  have m0 : 0 < m := Rat.lt_of_mul_lt_mul_right (by rw [Rat.zero_mul]; grind) (Rat.le_of_lt pos)
  have u0 : 0 < u := by grind
  have mm := Rat.mul_le_mul_of_nonneg_left cap (Rat.le_of_lt m0)
  rw [Rat.mul_one] at mm
  have margin : m < m * d 1 / d 2 :=
    (Rat.lt_div_iff pos').mpr (Rat.mul_lt_mul_of_pos_left drop m0)
  let t := (m + min u (m * d 1 / d 2)) / 2
  have low : m < t := by unfold t; rw [Rat.min_def]; split <;> grind
  have high : t < u := by unfold t; rw [Rat.min_def]; split <;> grind
  have short : t * d 2 < m * d 1 := by
    apply (Rat.lt_div_iff pos').mp
    unfold t; rw [Rat.min_def]; split <;> grind
  have bpos : 0 < t / u := (Rat.lt_div_iff u0).mpr (by rw [Rat.zero_mul]; grind)
  have bsm : t / u < 1 := (Rat.div_lt_iff u0).mpr (by rw [Rat.one_mul]; exact high)
  let p : Post := ⟨0, 1, l⟩
  let r : Post := ⟨1, 1, m⟩
  let q : Post := ⟨2, t/u, u⟩
  let z : Post := ⟨3, d 1, m⟩
  have pval : p.adjusted = l := Rat.one_mul _
  have rval : r.adjusted = m := Rat.one_mul _
  have qval : q.adjusted = t := Rat.div_mul_cancel (by grind)
  have zval : z.adjusted = m * d 1 := Rat.mul_comm _ _
  have sort : ordered Post.base [p,r,q] = [p,r,q] := by
    apply List.mergeSort_of_pairwise
    simp [ahead,p,r,q]
    all_goals grind
  have sw : Swap.exchange [p,r,q] = [q,r,p] := by
    have rq : r.adjusted < q.adjusted := by rw [rval,qval]; exact low
    have pq : p.adjusted < q.adjusted := by rw [pval,qval]; grind
    have ne : r ≠ q := by intro eq; rw [eq] at rq; grind
    simp [Swap.exchange, Swap.winner, rq, pq]
    simp [List.replace, beq_eq_false_iff_ne.mpr (Ne.symm ne)]
  have ok : (([[p,r,q],[z]] : Feed).flatten.map Post.id).Nodup := by simp [p,r,q,z]
  refine ⟨[[p,r,q],[z]], ?_, ok, ?_⟩
  · intro xs hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [Allowed,p,r,q,hl,hm,hu,Rat.le_of_lt bpos]; decide +kernel
    · simp [Allowed,z,hm,Rat.le_of_lt pos]
  · have before : old d [p,r,q] = [⟨p,1⟩,⟨r,d 1⟩,⟨q,d 2⟩] := by
      simp [old,sort,slots,List.zipIdx_cons,hd.1]
    have other : old d [z] = [⟨z,1⟩] := by simp [old,ordered,slots,List.zipIdx_cons,hd.1]
    have after : new d [p,r,q] = [⟨q,1⟩,⟨r,d 1⟩,⟨p,d 2⟩] := by
      simp [new,sort,sw,slots,List.zipIdx_cons,hd.1]
    have same : new d [z] = [⟨z,1⟩] := by
      simp [new,ordered,Swap.exchange,Swap.winner,slots,List.zipIdx_cons,hd.1]
    apply loses ok before other after same
    · simpa only [Award.score, Rat.mul_one, pval, rval] using bad
    · simpa only [Award.score, qval, rval] using short
    · simp only [Award.score, Rat.mul_one, zval, rval]
    · exact show 1 ≤ 3 by decide
    · simp only [Award.score, Rat.mul_one, qval, rval]; grind

theorem sharp {d : Schedule} {W : Weights}
    (hd : Proper d) (fall : Falling d) (nonneg : ∀ w, W w → 0 ≤ w) :
    Holds d W ↔ Gap d W := by
  refine ⟨?_, sufficient hd fall nonneg⟩
  intro all l m u hl hm hu mid
  by_cases le : m * d 1 ≤ l
  · exact le
  obtain ⟨ps, ok, ids, a, b⟩ := witness hd (fall 1 2 (by decide) (by decide))
    hl hm hu (nonneg _ hl) mid (by grind)
  have := all ps ok ids 2
  omega

/-- For an interval of weights the inequality becomes non-strict at the
endpoint even though the gap only refers to submaximal weights. -/
theorem interval {d : Schedule} (hd : Proper d) (fall : Falling d)
    {l u : Rat} (nonneg : 0 ≤ l) (range : l ≤ u) :
    Holds d (fun w => l ≤ w ∧ w ≤ u) ↔ u * d 1 ≤ l := by
  rw [sharp hd fall (by intro w hw; exact Rat.le_trans nonneg hw.1)]
  constructor
  · intro gap
    have pos := (hd.2 1).1
    have cap := (hd.2 1).2
    have le := Rat.mul_le_mul_of_nonneg_left cap nonneg
    rw [Rat.mul_one] at le
    by_cases ok : u * d 1 ≤ l
    · exact ok
    have low : l ≤ l / d 1 := by
      by_cases lt : l / d 1 < l
      · have := (Rat.div_lt_iff pos).mp lt
        grind
      · grind
    have high : l / d 1 < u := (Rat.div_lt_iff pos).mpr (by grind)
    let m := (l / d 1 + u) / 2
    have small : m < u := by unfold m; grind
    have big : l / d 1 < m := by unfold m; grind
    have x := gap l m u ⟨Rat.le_refl,range⟩ ⟨by grind, Rat.le_of_lt small⟩
      ⟨range,Rat.le_refl⟩ small
    have y := (Rat.div_lt_iff pos).mp big
    grind
  · intro ok a m b ha hm _ _
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hm.2 (Rat.le_of_lt (hd.2 1).1))
      (Rat.le_trans ok ha.1)

end ReplyParadox.Sharp
