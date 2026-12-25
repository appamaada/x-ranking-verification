import Proof.Four

/-!
The choice in a two-author block can be coded by one bit. A diagonal
uses IDs 0 and 3. The other assignment uses IDs 1 and 2. Rank comparisons
use the original tweet IDs. The two authors' IDs are consecutive pairs.
-/
namespace ThreadChoice.Four
open Pointwise Monotone

def edge (d : Bool) (a : Nat) : Nat :=
  if a = 0 then (if d then 0 else 1) else (if d then 3 else 2)

def block (d : Bool) : Page := [edge d 0,edge d 1]

def diag (s : Score) : Bool :=
  if max (s 2) (s 3) ≤ max (s 0) (s 1) then
    decide (s 1 < s 0 ∨ (s 0 = s 1 ∧ s 2 ≤ s 3))
  else
    decide (s 2 < s 3 ∨ (s 3 = s 2 ∧ s 1 ≤ s 0))

theorem block_sum (s : Score) :
    totalScore s (block (diag s)) = totalScore s (bestPair s) := by
  rw [bestPair,diag]
  split <;> split <;> simp_all [block,edge,totalScore] <;> grind

theorem edge_auth (d : Bool) {a : Nat} (ha : a < 2) :
    edge d a / 2 = a ∧ edge d a < 4 := by
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl <;> cases d <;> decide

def LocalChange (s t : Score) (a : Nat) : Prop :=
  (∀ i, i < 4 → s i ≤ t i) ∧ (∀ i, i < 4 → i / 2 ≠ a → t i = s i)

def LocalSafe (s t : Score) (a : Nat) (d e : Bool) : Prop :=
  s (edge d a) ≤ t (edge e a) ∧
  ∀ j, j < 2 → ahead t (edge e j) (edge e a) → ahead s (edge d j) (edge d a)

variable {s t : Score} {a : Nat}

/- If an author's scores rise inside a block, their displayed score
and position relative to the other author are protected. -/
set_option maxHeartbeats 1500000 in
theorem diag_safe (ha : a < 2) (h : LocalChange s t a) :
    LocalSafe s t a (diag s) (diag t) := by
  have h0 := h.1 0 (by decide)
  have h1 := h.1 1 (by decide)
  have h2 := h.1 2 (by decide)
  have h3 := h.1 3 (by decide)
  have cases : a = 0 ∨ a = 1 := by omega
  rcases cases with rfl | rfl
  · have u := h.2 2 (by decide) (by decide)
    have v := h.2 3 (by decide) (by decide)
    clear h
    simp [LocalSafe,diag,edge,ahead]
    grind
  · have u := h.2 0 (by decide) (by decide)
    have v := h.2 1 (by decide) (by decide)
    clear h
    simp [LocalSafe,diag,edge,ahead]
    grind

theorem fixed_safe (ha : a < 2) (h : LocalChange s t a) (d : Bool) :
    LocalSafe s t a d d := by
  have up := h.1 _ (edge_auth d ha).2
  refine ⟨up,?_⟩
  intro j hj new
  by_cases eq : j = a
  · subst j; simp [ahead] at new
  have same := h.2 (edge d j) (edge_auth d hj).2 (by rw [(edge_auth d hj).1]; exact eq)
  unfold ahead at *
  grind

/-- On crossing the threshold, the only author who could have raised
a score above the threshold now receives the highest score in the block. -/
theorem exit_safe (ha : a < 2) (h : LocalChange s t a) (d : Bool) (u : Rat)
    (low : ∀ i, i < 4 → 2 * s i ≤ u)
    (high : ¬ ∀ i, i < 4 → 2 * t i ≤ u) :
    LocalSafe s t a d (diag t) := by
  have h0 := low 0 (by decide)
  have h1 := low 1 (by decide)
  have h2 := low 2 (by decide)
  have h3 := low 3 (by decide)
  have top : ¬ (2*t 0 ≤ u ∧ 2*t 1 ≤ u ∧ 2*t 2 ≤ u ∧ 2*t 3 ≤ u) := by
    intro w
    apply high
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    grind
  have cases : a = 0 ∨ a = 1 := by omega
  rcases cases with rfl | rfl
  · have u' := h.2 2 (by decide) (by decide)
    have v := h.2 3 (by decide) (by decide)
    clear h high low
    cases d <;> simp [LocalSafe,diag,edge,ahead] <;> grind
  · have u' := h.2 0 (by decide) (by decide)
    have v := h.2 1 (by decide) (by decide)
    clear h high low
    cases d <;> simp [LocalSafe,diag,edge,ahead] <;> grind

end ThreadChoice.Four
