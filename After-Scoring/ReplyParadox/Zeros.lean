import ReplyParadox.Sharp
import ReplyParadox.TwoLevels

/-!
A zero at *any* later slot can break the all-cutoffs guarantee on
nonnegative inputs. We need an interleaved zero-score rival and stable ties.
-/
namespace ReplyParadox.Zeros
open Repair TopK General Sharp

private theorem runner {q : Post} (l : List Post) (p : Post)
    (low : p.adjusted < q.adjusted)
    (less : ∀ a ∈ l, a.adjusted < q.adjusted) :
    Swap.winner p (l ++ [q]) = q := by
  induction l generalizing p with
  | nil => simp [Swap.winner,low]
  | cons a xs ih =>
    rw [List.cons_append,Swap.winner,ih a (less a (by simp)) (by grind)]
    simp [low]

private theorem at_last {xs : List Post} {z : Post} {f : Rule}
    (hu : (([xs,[z]] : Feed).flatten.map Post.id).Nodup)
    (pres : ∀ ys, ((f ys).map Award.post).Perm ys)
    (one : f [z] = [⟨z,1⟩]) (len : 2 ≤ xs.length) :
    let g := cut xs.length (pool f [xs,[z]])
    distinct f [xs,[z]] xs.length = 1 + (if g ⟨z,1⟩ then 1 else 0) ∧
    (g ⟨z,1⟩ ↔ ¬∀ a ∈ f xs, g a) := by
  let g := cut xs.length (pool f [xs,[z]])
  have n := cut_size f [xs,[z]] xs.length ((ids pres _).nodup_iff.mpr hu)
  have length : (f xs).length = xs.length := by simpa using (pres xs).length_eq
  change (pool f [xs,[z]]).countP g = _ at n
  have shape : pool f [xs,[z]] = f xs ++ [⟨z,1⟩] := by simp [pool,one]
  have sum : (f xs).countP g + (if g ⟨z,1⟩ then 1 else 0) = xs.length := by
    conv at n => lhs; rw [shape]
    conv at n => rhs; rw [shape]
    simpa [List.countP_cons,length] using n
  have pos : 0 < (f xs).countP g := by split at sum <;> omega
  change authors f [xs,[z]] g = _ ∧ (g ⟨z,1⟩ ↔ ¬∀ a ∈ f xs, g a)
  rw [← List.countP_eq_length, length]
  simp only [authors,one,List.countP_cons,List.countP_nil,decide_eq_true_eq]
  grind

/-- Two distinct weights suffice for a loss if any diversity slot is zero. -/
theorem cannot_zero {d : Schedule} {W : Weights} (h0 : d 0 = 1)
    (nn : ∀ i, 0 ≤ d i) {l u : Rat} (hl : W l) (hu : W u)
    (lo : 0 ≤ l) (lt : l < u) (all : Holds d W) : ∀ j, 0 < d j := by
  intro j
  by_cases pos : 0 < d j
  · exact pos
  have zero : d j = 0 := by have := nn j; grind
  have jpos : 1 ≤ j := by
    by_cases e : j = 0
    · rw [e,h0] at zero; grind
    · omega
  let p : Post := ⟨0,1,l⟩
  let q : Post := ⟨j+1,1,u⟩
  let z : Post := ⟨j,0,u⟩
  let as : List Post := (List.range' 1 (j-1)).map fun i => ⟨i,1,l⟩
  let xs := p :: (as ++ [q])
  have data : ∀ a ∈ as, 0 < a.id ∧ a.id < j ∧ a.base = 1 ∧ a.weight = l := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_range'.mp hi
    simp; omega
  have order : xs.Pairwise (fun a b => a.id < b.id) := by
    rw [show xs = p :: (as ++ [q]) from rfl, List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, ?_, by simp, ?_⟩
    · simp only [List.mem_append,List.mem_singleton,p,q]; grind
    · rw [show as = _ from rfl, List.pairwise_map]
      exact List.pairwise_lt_range' 1
    · simp only [List.mem_singleton,q]; grind
  have info : ∀ a ∈ xs, a.base = 1 ∧ W a.weight ∧ a.id ≠ z.id := by
    simp only [xs,List.mem_append,List.mem_cons,p,q,z]
    grind
  have ids' : (([xs,[z]] : Feed).flatten.map Post.id).Nodup := by
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.map_append,List.map_cons,
      List.map_nil,List.nodup_append]
    refine ⟨List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (order.imp Nat.ne_of_lt)),
      by simp, ?_⟩
    intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_singleton.mp hb]
    exact (info r hr).2.2
  have valid : ∀ ys ∈ ([xs,[z]] : Feed), Allowed W ys := by
    intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · refine ⟨order.imp Nat.le_of_lt,fun a ha => ?_⟩
      have := info a ha
      grind
    · simp [Allowed,z,hu]
  have sorted : ordered Post.base xs = xs := by
    apply List.mergeSort_of_pairwise
    exact order.imp_of_mem (by intro a b ha hb _; simp [ahead,(info a ha).1,(info b hb).1])
  have lower : ∀ a ∈ as, a.adjusted < q.adjusted := by
    intro a ha
    simp [Post.adjusted,(data a ha).2.2.1,(data a ha).2.2.2,q,lt]
  have move : Swap.exchange xs = q :: (as ++ [p]) := by
    have low : p.adjusted < q.adjusted := by simp [p,q,Post.adjusted,lt]
    have no : q ∉ as := by intro h; have := lower q h; grind
    rw [show xs = p :: (as ++ [q]) from rfl, Swap.exchange,runner as p low lower,
      ite_eq_left low, List.replace_append_right no, List.replace_cons_self]
  have sz : 1 + as.length = j := by simp [as]; omega
  have len : 2 ≤ xs.length := by simp [xs]
  have a := at_last ids' (old_perm d) (by simp [old,ordered,slots,List.zipIdx_cons,h0]) len
  have b := at_last ids' (new_perm d) (by
    simp [new,ordered,slots,Swap.exchange,Swap.winner,List.zipIdx_cons,h0]) len
  have hit : cut xs.length (pool (old d) [xs,[z]]) ⟨z,1⟩ := by
    by_cases accept : cut xs.length (pool (old d) [xs,[z]]) ⟨z,1⟩
    · exact accept
    · have allOld := Classical.byContradiction (fun h => accept (a.2.mpr h))
      have member : (⟨q,0⟩ : Award) ∈ old d xs := by
        rw [old,sorted,show xs = p :: (as ++ [q]) from rfl,slots_cons,Nat.zero_add,
          slots_append,sz,slots_cons,zero]
        simp
      apply isCut _ _ _ _ _ (allOld _ member)
      simp [prior,Award.score,Post.adjusted,z,q]
  have miss : ¬cut xs.length (pool (new d) [xs,[z]]) ⟨z,1⟩ := by
    intro accept
    apply b.2.mp accept
    intro x hx
    apply isCut _ _ _ _ _ accept
    rw [new,sorted,move,slots_cons,h0] at hx
    rcases List.mem_cons.mp hx with e | h
    · simp [e,prior,Award.score,Post.adjusted,q,z]
      grind
    · obtain ⟨r,hr,i,_,_,rfl⟩ := slots_member h
      have facts : r.id < j ∧ r.base = 1 ∧ r.weight = l := by
        simp only [List.mem_append,List.mem_singleton,p] at hr; grind
      have nonnegative := Rat.mul_nonneg lo (nn i)
      simp [prior,Award.score,Post.adjusted,facts.2.1,facts.2.2,z]
      grind
  have cmp := all _ valid ids' xs.length
  rw [a.1,b.1,ite_eq_left hit,ite_eq_right miss] at cmp
  omega

/-- Complete global characterization for two distinct types and arbitrary
diversity multipliers in [0,1], with no assumed decay law. -/
theorem binary_iff {d : Schedule} {l u : Rat}
    (h0 : d 0 = 1) (bounds : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (lo : 0 ≤ l) (lt : l < u) :
    TwoLevels.GlobalAll d l u ↔ (∀ j, 0 < d j) ∧ TwoLevels.Boundary d l u := by
  have prop : (∀ j, 0 < d j) → Proper d :=
    fun pos => ⟨h0,fun j => ⟨pos j,(bounds j).2⟩⟩
  have le := Rat.le_of_lt lt
  constructor
  · intro h
    have pos := cannot_zero (W := fun w => w = l ∨ w = u)
      h0 (fun i => (bounds i).1) (Or.inl rfl) (Or.inr rfl) lo lt h
    exact ⟨pos,(TwoLevels.global_iff_boundary (prop pos) lo le).mp h⟩
  · rintro ⟨pos,bd⟩
    exact (TwoLevels.global_iff_boundary (prop pos) lo le).mpr bd

/-- In particular, if later slots cannot increase, strict positivity
is the only further restriction for the two-type universal statement. -/
theorem binary_nonincreasing {d : Schedule} {l u : Rat}
    (h0 : d 0 = 1) (bounds : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (lo : 0 ≤ l) (lt : l < u)
    (mono : Decreasing d) :
    TwoLevels.GlobalAll d l u ↔ ∀ j, 0 < d j := by
  rw [binary_iff h0 bounds lo lt]
  exact ⟨And.left,fun pos => ⟨pos, fun j i _ h => Or.inr (mono j i (Nat.le_of_lt h))⟩⟩

end ReplyParadox.Zeros
