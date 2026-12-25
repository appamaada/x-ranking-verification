import Proof.Four

/-!
The four-author pool is the disjoint union of two copies of the pair
problem. This file connects separate calls to the original selector with
the actual selection from the entire pool, including all score ties.
-/
namespace ThreadChoice.Four
open Pointwise Monotone

def combine (l r : Page) := l ++ r.map (·+4)

/- The finite check has no scores in it. The two pair assignments per
block and all possible global permutations give exactly the full pages. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem split_four : ∀ p ∈ tier four, ∃ l ∈ tier batch, ∃ r ∈ tier batch, p.Perm (combine l r) := by
  simp only [four_pages]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem combine_tier : ∀ l ∈ tier batch, ∀ r ∈ tier batch, combine l r ∈ tier four := by
  simp only [four_pages]
  decide +kernel

theorem total_perm (s : Score) {p q : Page} (h : p.Perm q) :
    totalScore s p = totalScore s q := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [totalScore] at ih ⊢; grind
  | swap x y l => simp [totalScore]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

theorem total_combine (s : Score) (l r : Page) :
    totalScore s (combine l r) = totalScore s l + totalScore (right s) r := by
  simp [totalScore,combine,List.sum_append,Function.comp_def]
  rfl

private theorem bounded {p : Page} (hp : p ∈ tier batch) {i : Nat} (hi : i ∈ p) : i < 4 := by
  have h := ((tier_iff _ _).mp hp).1.1.1 hi
  simp [batch] at h
  omega

/-- A local certificate beats the alternative within its own block.
The disjoint ID ranges keep its witness absent in the other block. -/
private theorem combine_better {s : Score} {l r u v : Page}
    (hl : l ∈ tier batch) (hu : u ∈ tier batch)
    (bl : Better s l u) (br : Better (right s) r v) :
    Better s (combine l r) (combine u v) := by
  intro i hi out
  rcases List.mem_append.mp hi with low | high
  · obtain ⟨j,hj,hno,hwin⟩ := bl i low (fun h => out (List.mem_append_left _ h))
    refine ⟨j,List.mem_append_left _ hj,?_,hwin⟩
    intro mem
    obtain ⟨k,_,eq⟩ := List.mem_map.mp ((List.mem_append.mp mem).resolve_left hno)
    have := bounded hl hj
    omega
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp high
    obtain ⟨j,hj,hno,hwin⟩ := br k hk (fun h => out
      (List.mem_append_right _ (List.mem_map_of_mem h)))
    refine ⟨j+4,List.mem_append_right _ (List.mem_map_of_mem hj),?_,?_⟩
    · intro mem
      rcases List.mem_append.mp mem with low | high
      · have := bounded hu low; omega
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp high
      exact hno ((show a = j by omega) ▸ ha)
    · simpa [ahead,right] using hwin

/-- Two mutually optimal choices have the same members. Indeed any
difference would require a score change even though scores are identical. -/
private theorem mutual_sub {s : Score} {p q : Page} (x : Better s p q) (y : Better s q p) :
    q ⊆ p := by
  intro i hi
  apply Classical.byContradiction
  intro out
  obtain ⟨_,_,_,wrong,_⟩ := first_entrant (author := fun _ => 0) (a := 1)
    x y (fun _ => Rat.le_refl) (fun _ _ => rfl) hi out
  contradiction

private theorem member_nodup {p : Page} (hp : p ∈ tier four) : p.Nodup := by
  have h := ((tier_iff _ _).mp hp).1.2
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at h
  rw [List.nodup_iff_pairwise_ne]
  exact h.imp fun h eq => h (congrArg _ eq)

private theorem full_pair (s : Score) : select batch s = reps batch s := by
  have len : (reps batch s).length = 2 := by
    have mem := reps_tier batch s
    rw [four_pages] at mem
    simp at mem
    rcases mem with e|e|e|e <;> simp [e]
  rw [select,extra,len,show batch.limit = 2 from rfl]
  simp

/-- As sets, the two independent selections give exactly the global page. -/
theorem factor_perm (s : Score) :
    (select four s).Perm (combine (select batch s) (select batch (right s))) := by
  have full : (reps four s).length = 4 := by
    have l := reps_max four s [0,3,4,7] (by simp [Match,Valid,four,List.Nodup])
    have u : (reps four s).length ≤ 4 := (reps_match four s).1.2.1
    simp at l
    omega
  have eq : select four s = reps four s := by
    rw [select,extra,full,show four.limit = 4 from rfl]
    simp
  rw [eq,full_pair,full_pair]
  have gl := reps_tier four s
  have parts := combine_tier _ (reps_tier batch s) _ (reps_tier batch (right s))
  have one := reps_opt four s _ parts
  have two : Better s (combine (reps batch s) (reps batch (right s))) (reps four s) := by
    obtain ⟨l,hl,r,hr,perm⟩ := split_four _ gl
    have localWin := combine_better (reps_tier batch s) hl
      (reps_opt batch s l hl) (reps_opt batch (right s) r hr)
    intro i hi out
    obtain ⟨x,hx,miss,ahead'⟩ := localWin i (perm.subset hi) out
    exact ⟨x,hx,fun h => miss (perm.subset h),ahead'⟩
  apply (List.perm_ext_iff_of_nodup (member_nodup gl) (member_nodup parts)).mpr
  exact fun _ => ⟨fun h => mutual_sub two one h,fun h => mutual_sub one two h⟩

theorem factor (s : Score) :
    totalScore s (select four s) =
      totalScore s (select batch s) + totalScore (right s) (select batch (right s)) := by
  rw [total_perm s (factor_perm s),total_combine]

end ThreadChoice.Four
