import Proof.Page
import Proof.Best

/-!
Statements about selected pages. The author, conversation key, stable ID,
page size and eligibility of each candidate are fixed by the same batch b.
-/
namespace ThreadChoice
open Monotone

def place (b : Batch) (s : Score) (a : Nat) :=
  1 + ((select b s).map b.author).idxOf a

def shown (b : Batch) (s : Score) (a : Nat) := a ∈ (select b s).map b.author

theorem represented {b : Batch} {s : Score} {a : Nat} (h : shown b s a) :
    ∃ x ∈ reps b s, b.author x = a := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp hy with first | tail
  · exact ⟨y, first, rfl⟩
  · exact List.mem_map.mp (no_new_author tail)

theorem highest {b : Batch} {s : Score} {x : Nat} (hx : x ∈ reps b s)
    {y : Nat} (hy : y ∈ select b s) (same : b.author x = b.author y) :
    s y ≤ s x := by
  rcases List.mem_append.mp hy with other | tail
  · have unique := (reps_match b s).2
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_iff_getElem] at unique
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp other
    rcases Nat.lt_trichotomy i j with lower | eq | higher
    · exact (unique i j hi hj lower same).elim
    · subst j; exact Rat.le_refl
    · exact (unique j i hj hi higher same.symm).elim
  · have step := ahead_of_unused (reps_tier b s) (reps_opt b s) hx
      (extra_ok tail).1 (extra_ok tail).2 same
    unfold ahead at step
    grind

theorem first_place {b : Batch} {s : Score} {x : Nat} (hx : x ∈ reps b s) :
    rank s (reps b s) x = place b s (b.author x) :=
  rank_idxOf_at_front (reps_sorted b s) (reps_match b s).2 hx (extra b s)

/-- One, several, or all tweets of a given author may improve. If the
author was represented, they remain represented. Their first returned
position and highest returned standalone score cannot get worse. -/
theorem improves (b : Batch) (s t : Score) (a : Nat)
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, b.author i ≠ a → t i = s i)
    (h : shown b s a) :
    shown b t a ∧ place b t a ≤ place b s a ∧
    ∃ y ∈ select b t, b.author y = a ∧
      (∀ z ∈ select b t, b.author z = a → t z ≤ t y) ∧
      (∀ z ∈ select b s, b.author z = a → s z ≤ t y) := by
  obtain ⟨x,hx,ax⟩ := represented h
  obtain ⟨y,hy,ay,up,ranked⟩ :=
    representative (reps_match b s).2 (reps_match b t).2
      (reps_opt b s _ (reps_tier b t)) (reps_opt b t _ (reps_tier b s))
      inc fixed hx ax
  rw [first_place hx, first_place hy, ax, ay] at ranked
  have inside : y ∈ select b t := List.mem_append_left _ hy
  exact ⟨List.mem_map.mpr ⟨y,inside,ay⟩,ranked,y,inside,ay,
    fun _ hz az => highest hy hz (ay.trans az.symm),
    fun _ hz az => Rat.le_trans (highest hx hz (ax.trans az.symm)) up⟩

/-- View any shorter prefix of the same selected page. -/
theorem stays_in_prefix (b : Batch) (s t : Score) (a k : Nat)
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, b.author i ≠ a → t i = s i)
    (h : a ∈ ((select b s).take k).map b.author) :
    a ∈ ((select b t).take k).map b.author := by
  have old : shown b s a :=
    ((List.take_sublist k (select b s)).map b.author).subset h
  obtain ⟨hi,place',_⟩ := improves b s t a inc fixed old
  rw [List.map_take] at h ⊢
  have earlier : ((select b s).map b.author).idxOf a < k := by
    have length := List.idxOf_lt_length_iff.mpr h
    rw [List.length_take] at length
    conv => lhs; rw [← List.take_append_drop k ((select b s).map b.author), List.idxOf_append, ite_eq_left h]
    omega
  have index : ((select b t).map b.author).idxOf a < ((select b t).map b.author).length :=
    List.idxOf_lt_length_iff.mpr hi
  unfold place at place'
  apply List.mem_take_iff_getElem.mpr
  exact ⟨((select b t).map b.author).idxOf a, by omega, List.getElem_idxOf index⟩

end ThreadChoice
