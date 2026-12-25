import Proof.Ratio

/-!
Two properties of Thread Choice for unrestricted fixed pools and exact
scores. Raising selected representatives keeps their set unchanged. A
different assignment covering those authors must hurt one of them whenever
a chosen tweet has no equally scoring alternative by the same author.
-/
namespace ThreadChoice.Rigid
open Monotone

private theorem nodup {b : Batch} {xs : Page} (h : xs ∈ tier b) : xs.Nodup := by
  have uniq := ((tier_iff _ _).mp h).1.2
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at uniq
  rw [List.nodup_iff_pairwise_ne]
  exact uniq.imp fun h eq => h (congrArg _ eq)

/-- With no change of score, two opposing lexicographic certificates
cannot admit an entrant. Apply the entrant theorem to a constant author
assignment with the improving author absent. -/
private theorem mutual_sub {s : Score} {xs ys : Page} (x : Better s xs ys)
    (y : Better s ys xs) : ys ⊆ xs := by
  intro i hi
  apply Classical.byContradiction
  intro out
  obtain ⟨_,_,_,wrong,_⟩ := first_entrant (author := fun _ => 0) (a := 1)
    x y (fun _ => Rat.le_refl) (fun _ _ => rfl) hi out
  contradiction

private theorem mutual_perm {s : Score} {b : Batch} {xs ys : Page}
    (hx : xs ∈ tier b) (hy : ys ∈ tier b) (x : Better s xs ys) (y : Better s ys xs) :
    xs.Perm ys := by
  apply (List.perm_ext_iff_of_nodup (nodup hx) (nodup hy)).mpr
  exact fun _ => ⟨fun h => mutual_sub y x h,fun h => mutual_sub x y h⟩

theorem select_full {b : Batch} {s : Score} (full : (reps b s).length = b.limit) :
    select b s = reps b s := by
  simp [select,extra,full]

/-- Every original lexicographic witness stays ahead of the same excluded
tweet. The order among selected representatives may change. -/
theorem anchored {b : Batch} {s t : Score} (inc : ∀ i, s i ≤ t i)
    (fixed : ∀ i, i ∉ reps b s → t i = s i) : (reps b t).Perm (reps b s) := by
  apply mutual_perm (reps_tier b t) (reps_tier b s) (reps_opt b t _ (reps_tier b s))
  intro i hi out
  obtain ⟨j,hj,absent,higher⟩ := reps_opt b s _ (reps_tier b t) i hi out
  refine ⟨j,hj,absent,?_⟩
  have up := inc j
  have unchanged := fixed i out
  unfold ahead at higher ⊢
  grind

/-- If every changed author received a strictly better tweet, each
departing tweet would have an entering witness ahead of it. That is
the reverse lexicographic certificate, impossible for a different set. -/
theorem loser {b : Batch} {s : Score} {ys : Page} (h : ys ∈ tier b)
    (same : ∀ i ∈ reps b s, b.author i ∈ ys.map b.author)
    (ties : ∀ i ∈ reps b s, ∀ j ∈ b.eligible, b.author i = b.author j → i ≠ j → s i ≠ s j)
    (diff : ¬ ys.Perm (reps b s)) :
    ∃ i ∈ reps b s, ∃ j ∈ ys, b.author i = b.author j ∧ s j < s i := by
  apply Classical.byContradiction
  intro none
  apply diff
  refine mutual_perm h (reps_tier b s) ?_ (reps_opt b s _ h)
  intro i hi out
  obtain ⟨j,hj,who⟩ := List.mem_map.mp (same i hi)
  have ne : i ≠ j := by intro eq; exact out (eq.symm ▸ hj)
  have entered : j ∉ reps b s := by
    intro mem
    have nd := (reps_match b s).2
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_iff_getElem] at nd
    obtain ⟨a,ha,ea⟩ := List.mem_iff_getElem.mp hi
    obtain ⟨c,hc,ec⟩ := List.mem_iff_getElem.mp mem
    rcases Nat.lt_trichotomy a c with lt|eq|lt
    · exact nd a c ha hc lt (by rw [ea,ec,who])
    · subst c; exact ne (ea.symm.trans ec)
    · exact nd c a hc ha lt (by rw [ea,ec,who])
  have eligible := ((tier_iff _ _).mp h).1.1.1 hj
  have unequal := ties i hi j eligible who.symm ne
  have noDrop : ¬s j < s i := fun lt => none ⟨i,hi,j,hj,who.symm,lt⟩
  exact ⟨j,hj,entered,Or.inl (by grind)⟩

end ThreadChoice.Rigid
