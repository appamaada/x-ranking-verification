import Std

/-! A finite optimizer with a proof of permutation coverage.
    The feasibility check and numeric objective are parameters. -/

namespace Optimizer

/-- All ways to insert x, including at the end. -/
def insertions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertions x ys).map (y :: ·)

private theorem insertion_sound {x : Nat} {xs ys : List Nat}
    (h : xs ∈ insertions x ys) : xs.Perm (x :: ys) := by
  induction ys generalizing xs with
  | nil =>
    rw [insertions, List.mem_singleton] at h
    exact .of_eq h
  | cons y ys ih =>
    rw [insertions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨zs, hz, rfl⟩
    · exact .rfl
    · exact ((ih hz).cons y).trans (.swap x y ys)

private theorem insertion_complete (x : Nat) (p s : List Nat) :
    p ++ x :: s ∈ insertions x (p ++ s) := by
  induction p with
  | nil => cases s <;> simp [insertions]
  | cons y p ih =>
    rw [List.cons_append, List.cons_append, insertions, List.mem_cons, List.mem_map]
    exact .inr ⟨_, ih, rfl⟩

/-- Enumerate permutations of post IDs. On repeated inputs, duplicates are harmless. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertions x)

theorem mem_perms {a b : List Nat} : a ∈ perms b ↔ a.Perm b := by
  induction b generalizing a with
  | nil => simp [perms]
  | cons x xs ih =>
    rw [perms, List.mem_flatMap]
    constructor
    · rintro ⟨ys, hys, hy⟩
      exact (insertion_sound hy).trans ((ih.mp hys).cons x)
    · intro h
      have hx : x ∈ a := h.mem_iff.mpr (by simp)
      obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
      exact ⟨p ++ s, ih.mpr (List.perm_middle.symm.trans h).cons_inv,
        insertion_complete x p s⟩

section Search
variable {α : Type} (safe : α → Bool) (cost gain : α → Nat) (budget : Nat) (xs : List α)

/-- Feasibility includes membership in the provided universe of candidates. -/
def Feasible (safe : α → Bool) (cost : α → Nat) (budget : Nat)
    (xs : List α) (x : α) : Prop :=
  x ∈ xs ∧ safe x = true ∧ cost x ≤ budget

/-- Check the displacement bound before running the safety test. -/
def allowed (safe : α → Bool) (cost : α → Nat) (budget : Nat) (xs : List α) : List α :=
  xs.filter fun x => decide (cost x ≤ budget) && safe x

theorem mem_allowed {x : α} :
    x ∈ allowed safe cost budget xs ↔ Feasible safe cost budget xs x := by
  simp [allowed, Feasible, and_comm]

/-- Return the first feasible maximizer, or none if no schedule qualifies. -/
def best : Option α := (allowed safe cost budget xs).maxOn? gain

/-- Any feasible candidate guarantees that the solver returns a witness. -/
theorem complete {x : α} (hx : Feasible safe cost budget xs x) :
    ∃ y, best safe cost gain budget xs = some y := by
  exact Option.isSome_iff_exists.mp (List.isSome_maxOn?_of_mem
    ((mem_allowed safe cost budget xs).mpr hx))

/-- The selected schedule is feasible and bounds every feasible competitor. -/
theorem optimal {y : α} (h : best safe cost gain budget xs = some y) :
    Feasible safe cost budget xs y ∧
    ∀ x, Feasible safe cost budget xs x → gain x ≤ gain y := by
  refine ⟨(mem_allowed safe cost budget xs).mp (List.maxOn?_mem h), ?_⟩
  intro x hx
  have hm := (mem_allowed safe cost budget xs).mpr hx
  have hu := List.le_apply_get_maxOn?_of_mem (f := gain) hm
  unfold best at h
  rw [Option.get_of_eq_some _ h] at hu
  exact hu

/-- A zero fallback defines the curve even when the feasible set is empty.
    Use best to distinguish no feasible schedule from a zero-gain optimum. -/
def value : Nat := ((best safe cost gain budget xs).map gain).getD 0

theorem upper_bound {x : α} (hx : Feasible safe cost budget xs x) :
    gain x ≤ value safe cost gain budget xs := by
  obtain ⟨y, hy⟩ := complete safe cost gain budget xs hx
  simpa [value, hy] using (optimal safe cost gain budget xs hy).2 x hx

/-- Relaxing the displacement limit can never reduce the best value. -/
theorem monotone {d e : Nat} (h : d ≤ e) :
    value safe cost gain d xs ≤ value safe cost gain e xs := by
  cases hs : best safe cost gain d xs with
  | none => simp [value, hs]
  | some y =>
    obtain ⟨hm, hok, hc⟩ := (optimal safe cost gain d xs hs).1
    have hu := upper_bound safe cost gain e xs (x := y) ⟨hm, hok, Nat.le_trans hc h⟩
    simpa [value, hs] using hu

/-- A jump also proves necessity. Every safe candidate matching the new value
    has at least the new cost, so no tighter budget can realize the gain. -/
theorem jump_necessary {d : Nat} (jump :
    value safe cost gain d xs < value safe cost gain (d + 1) xs)
    {x : α} (hm : x ∈ xs) (hs : safe x = true)
    (hx : value safe cost gain (d + 1) xs ≤ gain x) : d + 1 ≤ cost x := by
  apply Nat.le_of_not_gt
  intro hc
  have hu := upper_bound safe cost gain d xs (x := x) ⟨hm, hs, by omega⟩
  omega

end Search

/-- For the permutation search the upper bound applies to all rearrangements,
    including any that were not supplied explicitly as a witness. -/
theorem permutation_optimal (safe : List Nat → Bool) (cost gain : List Nat → Nat)
    (budget : Nat) (xs : List Nat) {y : List Nat}
    (h : best safe cost gain budget (perms xs) = some y) :
    (y.Perm xs ∧ safe y = true ∧ cost y ≤ budget) ∧
    ∀ x : List Nat, x.Perm xs → safe x = true → cost x ≤ budget → gain x ≤ gain y := by
  obtain ⟨⟨hm, hs, hc⟩, hu⟩ := optimal safe cost gain budget (perms xs) h
  exact ⟨⟨mem_perms.mp hm, hs, hc⟩, fun x hp hok hd => hu x ⟨mem_perms.mpr hp, hok, hd⟩⟩

end Optimizer
