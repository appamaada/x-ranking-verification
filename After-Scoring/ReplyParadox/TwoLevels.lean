import ReplyParadox.General

/-!
Sharp condition for two individual factors with positive, possibly
nonmonotone diversity discounts. The second post of the author is at
index 1. A rebound at index i > j ≥ 1 is harmless if the high individual
factor at i still cannot outrank the low type in the first position.
-/

namespace ReplyParadox.TwoLevels
open Repair TopK General

def Boundary (d : Schedule) (lo hi : Rat) :=
  ∀ j i : Nat, 1 ≤ j → j < i → hi * d i ≤ lo ∨ d i ≤ d j

def LocalAll (d : Schedule) (lo hi : Rat) :=
  ∀ xs : List Post, xs.Pairwise (fun a b => a.id < b.id) → Binary lo hi xs →
    LocalCounts (old d xs) (new d xs)

theorem safe_of_boundary {d : Schedule} {xs : List Post} {lo hi : Rat}
    (hd : Proper d) (safe : Boundary d lo hi) (lo0 : 0 ≤ lo) (levels : lo ≤ hi)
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

    rcases safe (1+as.length) i (by omega) lower with cap | falling
    · left
      have br := data.1 r (by simp [hr])
      have tied := ids.1 r (by simp [hr])
      have pw0 : 0 < p.weight := by
        have h := Rat.mul_pos (show 0 < hi by grind) (hd.2 i).1
        grind
      have le := Rat.mul_le_mul_of_nonneg_right
        (show r.weight ≤ hi by grind) (Rat.le_of_lt (hd.2 i).1)
      have bound := Rat.mul_le_mul_of_nonneg_left
        (show r.weight * d i ≤ p.weight by grind) vr.1
      rw [← Rat.mul_assoc] at bound
      have total := Rat.mul_le_mul_of_nonneg_right br (Rat.le_of_lt pw0)
      have strict : r.base < p.base → r.base * p.weight < p.base * p.weight :=
        fun h => Rat.mul_lt_mul_of_pos_right h pw0
      apply decide_eq_true
      simp only [Award.score, Post.adjusted, Rat.mul_one]
      grind
    · right
      exact prior_of_base_weight vr.1 (data.2.2.1.1 r hr)
        (ids.2.2.1.1 r hr) (by grind) (by grind)
        (Rat.le_of_lt (hd.2 i).1) (hd.2 _).1 falling

theorem top_k_boundary {d : Schedule} {ps : Feed} {lo hi : Rat}
    (hd : Proper d) (safe : Boundary d lo hi) (lo0 : 0 ≤ lo) (levels : lo ≤ hi)
    (valid : ∀ xs ∈ ps, xs.Pairwise (fun a b => a.id ≤ b.id) ∧ Binary lo hi xs)
    (input : (ps.flatten.map Post.id).Nodup) (k : Nat) :
    distinct (old d) ps k ≤ distinct (new d) ps k :=
  top_k hd (fun xs hx => safe_of_boundary hd safe lo0 levels (valid xs hx).1
    (valid xs hx).2) input k

theorem local_of_boundary {d : Schedule} {lo hi : Rat}
    (hd : Proper d) (safe : Boundary d lo hi) (lo0 : 0 ≤ lo) (levels : lo ≤ hi) :
    LocalAll d lo hi := by
  intro xs h bin
  have v := safe_of_boundary hd safe lo0 levels (h.imp (fun t => Nat.le_of_lt t)) bin
  exact local_swap hd (ps := [xs]) (by simpa) xs (by simp)

/-- The zero multiplier is a real boundary. At k=2 the zero-score tie
switches from a different author to the newly demoted same-author post. -/
def zeroTail (i : Nat) : Rat := if i = 0 then 1 else 0
def zeroFeed : Feed := [[⟨0, 1, 1/2⟩, ⟨2, 1, 1⟩], [⟨1, 0, 1⟩]]

theorem zero_failure :
    distinct (old zeroTail) zeroFeed 2 = 2 ∧ distinct (new zeroTail) zeroFeed 2 = 1 := by
  simp only [distinct, authors, pool, zeroFeed, List.countP_cons, List.countP_nil,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
  have pos : (0 : Rat) < 1 / 2 := by decide +kernel
  have less : (1 / 2 : Rat) < 1 := by decide +kernel
  simp +decide [old, new, ordered, List.mergeSort,
    slots, cut, List.countP_cons, List.countP_nil, List.zipIdx_cons, Swap.exchange, Swap.winner,
    List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd,
    Post.adjusted, Award.score, prior, zeroTail, ahead, pos, less]

private def fill (lo : Rat) (s n : Nat) : List Post :=
  (List.range' s n).map fun i => ⟨i,1,lo⟩

private theorem fill_info {lo : Rat} {s n : Nat} {r : Post} (hr : r ∈ fill lo s n) :
    s ≤ r.id ∧ r.id < s+n ∧ r.base = 1 ∧ r.weight = lo := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_range'.mp hi
  simp; omega

private theorem fill_pair (lo : Rat) (s n : Nat) :
    (fill lo s n).Pairwise (fun a b => a.id < b.id) := by
  rw [fill, List.pairwise_map]
  exact List.pairwise_lt_range' 1

private theorem exchange_of_shape {p q : Post} {as bs : List Post}
    (better : p.adjusted < q.adjusted)
    (front : ∀ r ∈ as, r.adjusted < q.adjusted)
    (back : ∀ r ∈ bs, r.adjusted ≤ q.adjusted) :
    Swap.exchange (p :: (as ++ q :: bs)) = q :: (as ++ p :: bs) := by
  have win : ∀ (l : List Post) (x : Post), x.adjusted < q.adjusted →
      (∀ r ∈ l, r.adjusted < q.adjusted) → Swap.winner x (l ++ q :: bs) = q := by
    intro l
    induction l with
    | nil =>
      intro x hx _
      have chosen : Swap.winner q bs = q := by
        cases bs with
        | nil => rfl
        | cons b tail =>
          have hmem : Swap.winner b tail ∈ b :: tail := by
            clear back
            induction tail generalizing b with
            | nil => simp [Swap.winner]
            | cons c cs ih =>
              simp only [Swap.winner]
              split
              · exact List.mem_cons_of_mem _ (ih c)
              · simp
          have z := back _ hmem
          rw [Swap.winner]
          split <;> grind
      rw [List.nil_append, Swap.winner, chosen, ite_eq_left hx]
    | cons r rs ih =>
      intro x hx h
      rw [List.cons_append, Swap.winner, ih r (h r (by simp)) (fun s hs => h s (by simp [hs]))]
      simp [hx]
  have absent : q ∉ as := fun h => Rat.lt_irrefl (front q h)
  rw [Swap.exchange, win as p better front, ite_eq_left better,
    List.replace_append_right absent, List.replace_cons_self]


def GlobalAll (d : Schedule) (lo hi : Rat) :=
  ∀ ps : Feed, (∀ xs ∈ ps, xs.Pairwise (fun a b => a.id ≤ b.id) ∧ Binary lo hi xs) →
    (ps.flatten.map Post.id).Nodup →
    ∀ k, distinct (old d) ps k ≤ distinct (new d) ps k

/-- A rival ties the untouched post r and follows both contenders in
input order. The old score cut must include the rival, but the new one
includes q and r instead. -/
private theorem two_seats {d : Schedule} {xs : List Post} {t : Post} {q r : Award}
    {low rest : List Award}
    (hu : (([xs,[t]] : Feed).flatten.map Post.id).Nodup)
    (before : old d xs = low ++ [r]) (other : old d [t] = [⟨t,1⟩])
    (after : new d xs = q :: (rest ++ [r])) (same : new d [t] = [⟨t,1⟩])
    (lower : ∀ a ∈ low, a.score < r.score)
    (tr : (⟨t,1⟩ : Award).score = r.score)
    (rt : prior r ⟨t,1⟩) (qt : prior q ⟨t,1⟩) :
    distinct (old d) [xs,[t]] 2 = 2 ∧ distinct (new d) [xs,[t]] 2 = 1 := by
  let g := cut 2 (pool (old d) [xs,[t]])
  let h := cut 2 (pool (new d) [xs,[t]])
  have hg : IsCut g := isCut 2 _
  have hh : IsCut h := isCut 2 _
  have n := cut_size (old d) [xs,[t]] 2 ((ids (old_perm d) _).nodup_iff.mpr hu)
  have m := cut_size (new d) [xs,[t]] 2 ((ids (new_perm d) _).nodup_iff.mpr hu)
  change (pool (old d) [xs,[t]]).countP g = _ at n
  change (pool (new d) [xs,[t]]).countP h = _ at m
  simp only [pool, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    before, other, after, same, List.countP_append, List.countP_cons, List.countP_nil,
    List.length_append, List.length_cons, List.length_nil] at n m
  have gt : g ⟨t,1⟩ := by
    apply Classical.byContradiction
    intro nt
    have z : low.countP g = 0 := by
      apply List.countP_eq_zero.mpr
      intro a ha ga
      exact nt (hg _ _ (decide_eq_true (Or.inl (by rw [tr];exact lower a ha))) ga)
    split at n <;> omega
  have gr := hg _ _ rt gt
  have ht : ¬h ⟨t,1⟩ := by
    intro yes
    have hr := hh _ _ rt yes
    have hq := hh _ _ qt yes
    rw [ite_eq_left hr, ite_eq_left hq, ite_eq_left yes] at m
    omega
  have pos : 0 < (q :: (rest ++ [r])).countP h := by
    simp only [List.countP_cons, List.countP_append, List.countP_nil]
    rw [ite_eq_right ht] at m
    omega
  have good : 0 < (low ++ [r]).countP g := List.countP_pos_iff.mpr ⟨r,by simp,gr⟩
  change authors (old d) [xs,[t]] g = 2 ∧ authors (new d) [xs,[t]] h = 1
  simp only [authors, List.countP_cons, List.countP_nil, before, other, after, same,
    decide_eq_true_eq, List.countP_append] at good pos ⊢
  grind

private theorem filler_bound {d : Schedule} (hd : Proper d) (lo0 : 0 ≤ lo)
    {s n k : Nat} {a : Award} (ha : a ∈ slots d (fill lo s n) k) : a.score ≤ lo := by
  obtain ⟨t,ht,i,_,_,rfl⟩ := slots_member ha
  have f := fill_info ht
  have b := Rat.mul_le_mul_of_nonneg_left (hd.2 i).2 lo0
  simpa [Award.score,Post.adjusted,f.2.2.1,f.2.2.2] using b
/-- A violating rebound yields one low-weight head, two high-weight
contenders at indices j and i, and low-weight filler elsewhere. All
bases equal one and the IDs are strictly increasing. -/
private theorem boundary_of_either {d : Schedule} {lo hi : Rat}
    (hd : Proper d) (lo0 : 0 ≤ lo) (levels : lo ≤ hi)
    (all : LocalAll d lo hi ∨ GlobalAll d lo hi) : Boundary d lo hi := by
  intro j i hj hj'
  apply Classical.byContradiction
  intro bad
  have rise : d j < d i := by grind
  have over : lo < hi * d i := by grind
  have cap := Rat.mul_le_mul_of_nonneg_left (hd.2 i).2 (show 0 ≤ hi by grind)
  rw [Rat.mul_one] at cap
  have lt : lo < hi := by grind
  let p : Post := ⟨0,1,lo⟩
  let q : Post := ⟨j,1,hi⟩
  let r : Post := ⟨i,1,hi⟩
  let as := fill lo 1 (j-1)
  let mid := fill lo (j+1) (i-(j+1))
  let bs := mid ++ [r]
  let xs := p :: (as ++ q :: bs)
  have f : ∀ a ∈ as, 0 < a.id ∧ a.id < j ∧ a.base = 1 ∧ a.weight = lo := by
    intro a ha
    have := fill_info (show a ∈ fill lo 1 (j-1) from ha)
    grind
  have b : ∀ a ∈ bs, j < a.id ∧ a.base = 1 ∧ (a.weight = lo ∨ a.weight = hi) := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · have := fill_info (show a ∈ fill lo (j+1) (i-(j+1)) from h)
      grind
    · simp only [List.mem_singleton] at h
      simp [h,r,hj']
  have bsids : bs.Pairwise (fun a b => a.id < b.id) := by
    rw [show bs = mid ++ [r] from rfl, List.pairwise_append]
    refine ⟨fill_pair _ _ _,by simp,?_⟩
    intro t ht v hv
    have := fill_info (show t ∈ fill lo (j+1) (i-(j+1)) from ht)
    simp only [List.mem_singleton] at hv
    rw [hv]
    change t.id < i
    omega
  have allids : xs.Pairwise (fun a b => a.id < b.id) := by
    rw [show xs = p :: (as ++ q :: bs) from rfl, List.pairwise_cons,
      List.pairwise_append, List.pairwise_cons]
    refine ⟨?_, fill_pair _ _ _, ⟨?_,bsids⟩, ?_⟩
    · simp only [List.mem_append,List.mem_cons,p,q]
      grind
    · intro a ha; exact (b a ha).1
    · simp only [List.mem_cons,q]
      grind
  have data : ∀ a ∈ xs, a.base = 1 ∧ (a.weight = lo ∨ a.weight = hi) := by
    simp only [xs,List.mem_append,List.mem_cons,p,q]
    grind
  have sorted : ordered Post.base xs = xs := by
    apply List.mergeSort_of_pairwise
    exact allids.imp_of_mem (by
      intro a z ha hz _
      simp [ahead,(data a ha).1,(data z hz).1])
  have bin : Binary lo hi xs := by
    intro a ha
    have := data a ha
    grind
  have better : p.adjusted < q.adjusted := by simpa [p,q,Post.adjusted]
  have front : ∀ a ∈ as, a.adjusted < q.adjusted := by
    intro a ha
    have := f a ha
    simp [q,Post.adjusted,this.2.2.1,this.2.2.2,lt]
  have back : ∀ a ∈ bs, a.adjusted ≤ q.adjusted := by
    intro a ha
    have := b a ha
    simp [q, Post.adjusted,this.2.1]
    grind
  have len : 1 + as.length = j := by simp [as,fill];omega
  have len' : 1 + as.length + 1 + mid.length = i := by simp [as,mid,fill];omega
  have lose := Rat.mul_lt_mul_of_pos_left rise (show 0 < hi by grind)
  rcases all with all | all
  · have outcome := all xs allids bin
    rw [old, new, sorted, show xs = p :: (as ++ q :: bs) from rfl,
      exchange_of_shape better front back] at outcome
    have pp : 0 ≤ p.adjusted := by simpa [p,Post.adjusted]
    have raise : d (1 + as.length) < 1 := by rw [len]; have := (hd.2 i).2; grind
    have cov := covered_of_local hd pp better raise outcome
    have hr : (⟨r,d i⟩ : Award) ∈ slots d as 1 ++ slots d bs (1 + as.length + 1) := by
      apply List.mem_append_right
      rw [show bs = mid ++ [r] from rfl, slots_append, len',slots_cons]
      simp
    have done := cov _ hr
    simp only [prior, Award.score, Post.adjusted, p, q, r, len, Rat.one_mul, Rat.mul_one,
      decide_eq_true_eq] at done
    grind
  let t : Post := ⟨i+1,d i,hi⟩
  have hu : (([xs,[t]] : Feed).flatten.map Post.id).Nodup := by
    have lifted : (xs ++ [t]).Pairwise (fun a b => a.id < b.id) := by
      rw [List.pairwise_append]
      refine ⟨allids, by simp, ?_⟩
      intro a ha z hz
      have m : ∀ a ∈ mid, a.id < i := by
        intro a ha
        have := fill_info (show a ∈ fill lo (j+1) (i-(j+1)) from ha)
        omega
      simp only [List.mem_singleton] at hz
      rw [hz]
      change a.id < i+1
      simp only [xs,bs,List.mem_cons,List.mem_append,p,q,r] at ha
      grind
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.Nodup,List.pairwise_map]
    exact lifted.imp (fun h => Nat.ne_of_lt h)
  have tvo : Binary lo hi [t] := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact ⟨Rat.le_of_lt (hd.2 i).1,Or.inr rfl⟩
  have valid : ∀ u ∈ [xs,[t]], u.Pairwise (fun a b => a.id ≤ b.id) ∧ Binary lo hi u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | e
    · exact ⟨allids.imp (fun h => Nat.le_of_lt h),bin⟩
    · rw [List.mem_singleton.mp e]
      exact ⟨by simp,tvo⟩
  have preserved := all _ valid hu 2
  let low := (⟨p,1⟩ : Award) :: (slots d as 1 ++ ⟨q,d j⟩ :: slots d mid (j+1))
  let rest := slots d as 1 ++ (⟨p,d j⟩ : Award) :: slots d mid (j+1)
  have len2 : j+1+mid.length = i := by omega
  have before : old d xs = low ++ [⟨r,d i⟩] := by
    rw [old, sorted, show xs = p :: (as ++ q :: (mid ++ [r])) from rfl, slots_cons, hd.1,
      Nat.zero_add, slots_append, len, slots_cons, slots_append, len2, slots_cons]
    simp [low, show ∀ k, slots d [] k = [] from fun k => rfl]
  have after : new d xs = ⟨q,1⟩ :: (rest ++ [⟨r,d i⟩]) := by
    rw [new, sorted, show xs = p :: (as ++ q :: bs) from rfl, exchange_of_shape better front back,
      show bs = mid ++ [r] from rfl, slots_cons, hd.1, Nat.zero_add, slots_append, len,
      slots_cons, slots_append, len2, slots_cons]
    simp [rest, show ∀ k, slots d [] k = [] from fun k => rfl]
  have other : old d [t] = [⟨t,1⟩] := by simp [old,ordered,slots,List.zipIdx_cons,hd.1]
  have same : new d [t] = [⟨t,1⟩] := by simp [new,ordered,slots,List.zipIdx_cons,hd.1,
    Swap.exchange,Swap.winner]
  have lower : ∀ a ∈ low, a.score < (⟨r,d i⟩ : Award).score := by
    intro a ha
    have sr : (⟨r,d i⟩ : Award).score = hi * d i := by simp [Award.score,r,Post.adjusted]
    rw [sr]
    simp only [low,List.mem_cons,List.mem_append] at ha
    rcases ha with e | h | e | h
    · simpa [e,Award.score,p,Post.adjusted] using over
    · have h₁ := filler_bound hd lo0 (s := 1) (n := j-1) h
      grind
    · simpa [e,Award.score,q,Post.adjusted] using lose
    · have h₂ := filler_bound hd lo0 (s := j+1) (n := i-(j+1)) h
      grind
  have tr : (⟨t,1⟩ : Award).score = (⟨r,d i⟩ : Award).score := by
    simp [t,r,Award.score,Post.adjusted, Rat.mul_comm]
  have rt : prior ⟨r,d i⟩ ⟨t,1⟩ := decide_eq_true (Or.inr ⟨tr.symm, by simp [r,t]⟩)
  have qt : prior ⟨q,1⟩ ⟨t,1⟩ := by
    apply decide_eq_true
    rw [tr]
    simp only [q,r,Award.score,Post.adjusted,Rat.one_mul,Rat.mul_one]
    grind
  have contradiction := two_seats hu before other after same lower tr rt qt
  omega

theorem boundary_of_local {d : Schedule} {lo hi : Rat}
    (hd : Proper d) (lo0 : 0 ≤ lo) (levels : lo ≤ hi)
    (all : LocalAll d lo hi) : Boundary d lo hi :=
  boundary_of_either hd lo0 levels (Or.inl all)

theorem global_iff_boundary {d : Schedule} {lo hi : Rat}
    (hd : Proper d) (lo0 : 0 ≤ lo) (levels : lo ≤ hi) :
    GlobalAll d lo hi ↔ Boundary d lo hi :=
  ⟨fun h => boundary_of_either hd lo0 levels (Or.inr h),
    fun h _ valid => top_k_boundary hd h lo0 levels valid⟩

theorem local_iff_boundary {d : Schedule} {lo hi : Rat}
    (hd : Proper d) (lo0 : 0 ≤ lo) (levels : lo ≤ hi) :
    LocalAll d lo hi ↔ Boundary d lo hi :=
  ⟨boundary_of_local hd lo0 levels, fun h => local_of_boundary hd h lo0 levels⟩

end ReplyParadox.TwoLevels
