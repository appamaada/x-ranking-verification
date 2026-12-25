import Proof.Exclusion
import Proof.Price

/-! Specialize the exclusion optimizer to the two-thread witness.
Both pages include Sacha (author 0), and only the split page includes
Ada (author 1). The feasible pages have IDs 0 (both) and 1 (split).
-/
namespace Diminishing.Gain
open Price Price.Page

def pages : List Nat := [0,1]

def has (p a : Nat) : Bool := decide (a = 0 ∨ (a = 1 ∧ p = 1))

def decode (p : Nat) : Page := if p = 0 then both else split

def score (d x a y : Rat) (p : Nat) : Rat := value d x a y (decode p)

def choose (d x a y : Rat) : Page :=
  match Exclusion.best (score d x a y) pages with
  | none => both  -- unreachable since pages is nonempty
  | some (_,p) => decode p

def authors (d x a y : Rat) : List Nat :=
  Exclusion.order has pages [0,1] (score d x a y)

/-- Every feasible baseline outcome is dominated in utility. -/
theorem dominates (d w : Rat) : Matches d w 1 (choose d) := by
  intro x a y _ _ _
  obtain ⟨p,_,winning,maximal⟩ :=
    Exclusion.optimal (score d x a y) pages (by decide)
  rw [Rat.one_mul,choose,winning]
  change value d x a y (published d w x a y) ≤ value d x a y (decode p)
  cases published d w x a y with
  | both => exact (maximal 0 (by decide)).1
  | split => exact (maximal 1 (by decide)).1

/-- Sacha's other reply rises from raw 32 to 48, hence from standalone 24
to 36. It still ranks below his 56 before the individual discount. The
benefit of switching is real, but it costs him his better tweet. -/
theorem strict_gain :
    published (5/8) (3/4) 56 45 24 = both ∧
    choose (5/8) 56 45 24 = both ∧
    authors (5/8) 56 45 24 = [0] ∧
    published (5/8) (3/4) 56 45 36 = both ∧
    choose (5/8) 56 45 36 = split ∧
    authors (5/8) 56 45 36 = [0,1] ∧
    value (5/8) 56 45 36 both = 157/2 ∧
    value (5/8) 56 45 36 split = 81 ∧
    value (5/8) 56 45 36 (published (5/8) (3/4) 56 45 36) <
      value (5/8) 56 45 36 (choose (5/8) 56 45 36) ∧
    best 56 36 (choose (5/8) 56 45 36) < best 56 24 (choose (5/8) 56 45 24) := by
  repeat' apply And.intro
  all_goals try decide +kernel
  unfold authors Exclusion.order
  have displayed : [0,1].filter (Exclusion.shown has pages (score (5/8) 56 45 36)) = [0,1] :=
    by decide +kernel
  rw [displayed]
  apply List.mergeSort_of_pairwise
  decide +kernel

end Diminishing.Gain
