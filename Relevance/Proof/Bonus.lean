import Proof.Pointwise

/-!
For the fully eligible two-author, two-thread batch, the IDs put both
of Sacha's tweets before Ada's on ties. If 0,1,2 tie for first and 3
trails, the alternative matching gives both authors a maximum score.
This is the only case in which preferring two global maxima (with
diagonal tie-break) changes the original policy.
-/
namespace ThreadChoice.Pointwise
open Monotone

def special (s : Score) := s 0 = s 1 ∧ s 0 = s 2 ∧ s 3 < s 0

instance (s : Score) : Decidable (special s) := by unfold special; infer_instance

def bonus (s : Score) : Page := if special s then [1,2] else select batch s

private theorem eq_reps (s : Score) : select batch s = reps batch s := by
  have two : (reps batch s).length = 2 := by
    have mem := reps_tier batch s
    rw [four_pages] at mem
    simp at mem
    rcases mem with e|e|e|e <;> simp [e]
  rw [select,extra,two,show batch.limit = 2 from rfl]
  simp

private theorem special_eq {s : Score} (h : special s) : select batch s = [0,3] := by
  rw [eq_reps]
  have ord := reps_sorted batch s
  have bst := reps_opt batch s [0,3] (by rw [four_pages]; decide)
  have mem := reps_tier batch s
  rw [four_pages] at mem
  simp at mem
  unfold special at h
  rcases mem with e | e | e | e
  · rw [e] at ord
    simp [ahead] at ord
    grind
  · rw [e] at bst
    have b := bst 0 (by simp) (by decide)
    simp [ahead] at b
    grind
  · rw [e] at bst
    have b := bst 0 (by simp) (by decide)
    simp [ahead] at b
    grind
  · exact e

theorem bonus_order (s : Score) :
    (bonus s).map batch.author = (select batch s).map batch.author := by
  rw [bonus]
  split
  · rename_i h
    rw [special_eq h]
    rfl
  · rfl

theorem bonus_dominates (s : Score) :
    totalScore s (select batch s) ≤ totalScore s (bonus s) := by
  rw [bonus]
  split
  · rename_i h
    rw [special_eq h]
    simp [totalScore]
    unfold special at h
    grind
  · exact Rat.le_refl

def tied : Score := fun i => if i < 3 then 1 else 0

theorem bonus_strict :
    totalScore tied (select batch tied) = 1 ∧ totalScore tied (bonus tied) = 2 := by
  rw [special_eq (show special tied by decide +kernel)]
  decide +kernel

/-- After Ada improves from the exceptional input, any Ada tweet in the
new page must attain at least the old common maximum. -/
private theorem ada_floor {s : Score} (eq : s 0 = s 1) (hi : s 0 ≤ s 2)
    {i : Nat} (mem : i ∈ bonus s) (author : batch.author i = 1) : s 0 ≤ s i := by
  have casesB : i = 2 ∨ i = 3 := by
    change i / 2 = 1 at author
    omega
  rcases casesB with rfl | rfl
  · exact hi
  rw [bonus,eq_reps] at mem
  split at mem
  · simp at mem
  rename_i ns
  have good := reps_tier batch s
  have bst := reps_opt batch s [1,2] (by rw [four_pages]; decide)
  rw [four_pages] at good
  simp at good
  unfold special at ns
  rcases good with e | e | e | e
  · rw [e] at bst
    have b := bst 2 (by simp) (by decide)
    simp [ahead] at b
    grind
  · simp [e] at mem
  · simp [e] at mem
  · rw [e] at bst
    have b := bst 2 (by simp) (by decide)
    simp [ahead] at b
    grind

private theorem bonus_lift (s : Score) {i : Nat} (hi : i ∈ select batch s) :
    ∃ j ∈ bonus s, batch.author j = batch.author i ∧ s i ≤ s j := by
  rw [bonus]
  split
  · rename_i h
    rw [special_eq h] at hi
    unfold special at h
    simp at hi
    rcases hi with rfl | rfl
    · exact ⟨1,by decide,rfl,by grind⟩
    · exact ⟨2,by decide,rfl,by grind⟩
  · exact ⟨i,hi,rfl,Rat.le_refl⟩

private theorem bonus_tier (s : Score) : bonus s ∈ tier batch := by
  rw [bonus,eq_reps]
  split
  · rw [four_pages]; decide
  · exact reps_tier _ _

private theorem unique : ∀ p ∈ tier batch, ∀ i ∈ p, ∀ j ∈ p,
    batch.author i = batch.author j → i = j := by rw [four_pages]; decide

/-- All prefix coverage, page length and both monotonicity guarantees
hold for arbitrary rational score profiles on this fixed batch. -/
theorem bonus_safe : Safe bonus := by
  constructor
  · intro s
    refine ⟨((tier_iff _ _).mp (bonus_tier s)).1.1,?_⟩
    intro q v
    have nd := ((tier_iff _ _).mp (bonus_tier s)).1.2
    have n : (bonus s).length = (select batch s).length := by
      simpa only [List.length_map] using congrArg List.length (bonus_order s)
    refine ⟨n.symm ▸ fill batch s q v,?_⟩
    intro k
    have uniq := ((List.take_sublist k (bonus s)).map _).nodup nd
    rw [distinct,distinct,firsts_id uniq,List.length_take,n]
    have sub := (firsts_sub batch.author (q.take k)).length_le
    rw [List.length_take] at sub
    have := fill batch s q v
    omega
  · intro s t a inc stay was
    rw [bonus_order] at was
    rw [bonus_order,bonus_order]
    obtain ⟨now,pos,y,hy,ay,_,up⟩ := improves batch s t a inc stay was
    obtain ⟨z,hz,az,higher⟩ := bonus_lift t hy
    have same := az.trans ay
    refine ⟨now,pos,z,hz,same,?_,?_⟩
    · intro w hw aw
      rw [unique _ (bonus_tier t) w hw z hz (aw.trans same.symm)]
      exact Rat.le_refl
    · intro w hw aw
      rw [bonus] at hw
      split at hw
      · rename_i h
        have old := special_eq h
        unfold special at h
        simp at hw
        rcases hw with rfl | rfl
        · rw [← h.1]
          exact Rat.le_trans (up 0 (by rw [old]; decide) (by exact aw)) higher
        · have one : a = 1 := aw.symm
          rw [one] at stay same
          have a0 := stay 0 (by decide)
          have a1 := stay 1 (by decide)
          have a2 := inc 2
          have floor := ada_floor (s := t) (by grind) (by grind) hz same
          rw [← h.2.1,← a0]
          exact floor
      · exact Rat.le_trans (up w hw aw) higher

theorem bonus_sorted (s : Score) : (bonus s).Pairwise (ahead s) := by
  rw [bonus,eq_reps]
  split
  · rename_i h
    simp [ahead,h.1.symm.trans h.2.1]
  · exact reps_sorted _ _

/-- An equivalent description in terms of global maxima. The first
branch prefers the diagonal when both matchings reach the maximum twice. -/
theorem bonus_formula (s : Score) :
    bonus s =
      if s 0 = s 3 ∧ s 1 ≤ s 0 ∧ s 2 ≤ s 0 then [0,3]
      else if s 1 = s 2 ∧ s 0 ≤ s 1 ∧ s 3 ≤ s 1 then [1,2]
      else select batch s := by
  rw [bonus]
  split
  · rename_i h
    unfold special at h
    split <;> try split
    all_goals grind
  rename_i ns
  unfold special at ns
  rw [eq_reps]
  have ord := reps_sorted batch s
  have mem := reps_tier batch s
  rw [four_pages] at mem
  simp at mem
  split
  · have bst := reps_opt batch s [0,3] (by rw [four_pages]; decide)
    rcases mem with e|e|e|e
    · rw [e] at ord
      simp [ahead] at ord
      grind
    · rw [e] at bst
      have b := bst 0 (by simp) (by decide)
      simp [ahead] at b
      grind
    · rw [e] at bst
      have b := bst 0 (by simp) (by decide)
      simp [ahead] at b
      grind
    · exact e
  split
  · have bst := reps_opt batch s [1,2] (by rw [four_pages]; decide)
    rcases mem with e|e|e|e
    · rw [e] at bst
      have b := bst 1 (by simp) (by decide)
      simp [ahead] at b
      grind
    · rw [e] at ord
      simp [ahead] at ord
      grind
    · exact e
    · rw [e] at bst
      have b := bst 1 (by simp) (by decide)
      simp [ahead] at b
      grind
  · rfl

end ThreadChoice.Pointwise
