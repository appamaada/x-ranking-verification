import Proof.Ratio

/-!
Quantitative compensation for an individual loss under a page-total
constraint. Pair authors with their corresponding entries on the other
page. Only equality of the author multisets matters for this argument.
-/
namespace ThreadChoice.Rigid

private theorem score_split (t : Score) (xs ys : Page) (i : Nat) :
    totalScore t (xs ++ i :: ys) = t i + totalScore t (xs ++ ys) := by
  simp [totalScore,List.sum_append]
  grind

/-- If every matched author's gain is at most g, the total gain cannot
exceed the number of people times g. -/
theorem sum_gap {b : Batch} {xs ys : Page} {t : Score} {g : Rat}
    (authors : (xs.map b.author).Perm (ys.map b.author))
    (small : ∀ i ∈ xs, ∀ j ∈ ys, b.author i = b.author j → t j ≤ t i + g) :
    totalScore t ys ≤ totalScore t xs + (xs.length : Rat) * g := by
  induction xs generalizing ys with
  | nil =>
    have len := authors.length_eq
    simp at len
    rw [List.length_eq_zero_iff.mp len.symm]
    simp [totalScore]; grind
  | cons i xs ih =>
    rw [List.map_cons] at authors
    obtain ⟨j,hj,aj⟩ := List.mem_map.mp (authors.subset List.mem_cons_self)
    have bound := small i List.mem_cons_self j hj aj.symm
    obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hj
    have move : (pre ++ j :: post).Perm (j :: (pre ++ post)) := List.perm_middle
    have part := authors.trans (move.map b.author)
    rw [List.map_cons,aj] at part
    have tail := ih part.cons_inv fun x hx y hy => small x (List.mem_cons_of_mem _ hx)
      y (move.symm.subset (List.mem_cons_of_mem _ hy))
    rw [score_split,List.length_cons,Rat.natCast_add,Rat.add_mul]
    have eq : totalScore t (i :: xs) = t i + totalScore t xs := by simp [totalScore]
    rw [eq]
    grind

/-- One loss exceeding n times the threshold, together with a nondecreasing
total score, forces at least one other author to gain more than the threshold. -/
theorem winner {b : Batch} {xs ys : Page} {t : Score} {g : Rat}
    (pos : 0 < g) (nx : (xs.map b.author).Nodup) (ny : (ys.map b.author).Nodup)
    (authors : (xs.map b.author).Perm (ys.map b.author))
    (loss : ∃ i ∈ xs, ∃ j ∈ ys, b.author i = b.author j ∧ (xs.length : Rat) * g < t i - t j)
    (nl : totalScore t xs ≤ totalScore t ys) :
    ∃ i ∈ xs, ∃ j ∈ ys, b.author i = b.author j ∧ t i + g < t j := by
  have aligned := (List.perm_ext_iff_of_nodup nx ny).mpr fun _ => authors.mem_iff
  apply Classical.byContradiction
  intro no
  obtain ⟨i,hi,j,hj,eq,gap⟩ := loss
  obtain ⟨xl,xr,rfl⟩ := List.mem_iff_append.mp hi
  obtain ⟨yl,yr,rfl⟩ := List.mem_iff_append.mp hj
  have xmove : (xl ++ i :: xr).Perm (i :: (xl ++ xr)) := List.perm_middle
  have ymove : (yl ++ j :: yr).Perm (j :: (yl ++ yr)) := List.perm_middle
  have part := ((xmove.map b.author).symm.trans aligned).trans (ymove.map b.author)
  rw [List.map_cons,List.map_cons,eq] at part
  have bound : totalScore t (yl ++ yr) ≤
      totalScore t (xl ++ xr) + ((xl ++ xr).length : Rat) * g := by
    apply sum_gap part.cons_inv
    intro x hx y hy same
    have nx' := xmove.symm.subset (List.mem_cons_of_mem _ hx)
    have ny' := ymove.symm.subset (List.mem_cons_of_mem _ hy)
    have deny : ¬ t x + g < t y := fun h => no ⟨x,nx',y,ny',same,h⟩
    grind
  rw [xmove.length_eq,List.length_cons,Rat.natCast_add,Rat.add_mul] at gap
  rw [score_split,score_split] at nl
  grind

end ThreadChoice.Rigid
