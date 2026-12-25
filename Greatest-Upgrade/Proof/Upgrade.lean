import Proof.Blocks
import Proof.Factor
import Proof.Wrap

/-!
Two rules with descending display order. Both use Best Pair in the first
block. The second normally uses Best Pair too. One rule can fix its second
assignment if the first block's gain pays for any loss in the second.
-/
namespace ThreadChoice.Four
open Pointwise Monotone

def Trigger (s : Score) : Prop :=
  (s 0 = s 1 ∧ s 2 < s 0 ∧ 0 ≤ s 3 ∧ s 3 < s 2) ∧
  ∀ i, i < 4 → 2 * right s i ≤ s 2 - s 3

instance (s : Score) : Decidable (Trigger s) := by
  let test := fun i => 2 * right s i ≤ s 2 - s 3
  have eq : (∀ i, i < 4 → test i) ↔ test 0 ∧ test 1 ∧ test 2 ∧ test 3 := by
    constructor
    · exact fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩
    · intro h i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      grind
  unfold Trigger
  exact @instDecidableAnd _ _ (by infer_instance) (decidable_of_iff _ eq.symm)

def mode (enabled : Bool) (s : Score) :=
  if enabled = true ∧ Trigger s then false else diag (right s)

def pick (enabled : Bool) (s : Score) (a : Nat) :=
  if a < 2 then edge (diag s) a else edge (mode enabled s) (a-2) + 4

def policy (enabled : Bool) (s : Score) := ordered s (pick enabled s)

variable {s t : Score} {a : Nat} {b : Bool}

theorem owner (b : Bool) (s : Score) (a : Nat) (ha : a < 4) :
    pick b s a / 2 = a := by
  rw [pick]
  split
  · rename_i h; exact (edge_auth _ h).1
  · have := edge_auth (mode b s) (show a-2 < 2 by omega)
    omega

theorem priority (b : Bool) (s : Score) : (policy b s).Pairwise (ahead s) :=
  ordered_sorted s (owner b s)

theorem assignment (b : Bool) (s : Score) :
    (policy b s).Perm (combine (block (diag s)) (block (mode b s))) := by
  exact ranked_perm s ((List.range 4).map (pick b s))

theorem policy_tier (b : Bool) (s : Score) : policy b s ∈ tier four := by
  have mem : ∀ d, block d ∈ tier batch := by rw [four_pages]; decide
  exact tier_perm (assignment b s) (combine_tier _ (mem _) _ (mem _))

theorem policy_total (b : Bool) (s : Score) :
    totalScore s (policy b s) =
      totalScore s (bestPair s) + totalScore (right s) (block (mode b s)) := by
  rw [total_perm _ (assignment b s), total_combine, block_sum]

theorem local_total (s : Score) :
    totalScore s (policy false s) =
      totalScore s (bestPair s) + totalScore (right s) (bestPair (right s)) := by
  rw [policy_total]
  simp [mode,block_sum]

/-- At the special tie, Thread Choice picks the first tweet by ID. -/
theorem gain (h : Trigger s) :
    totalScore s (select batch s) = s 0 + s 3 ∧
    totalScore s (bestPair s) = s 0 + s 2 ∧ diag s = false := by
  obtain ⟨⟨eq,lt,_,more⟩,_⟩ := h
  have mem := reps_tier batch s
  have cmp := reps_opt batch s [0,3] (by rw [four_pages]; decide)
  rw [four_pages] at mem
  simp at mem
  have two : (reps batch s).length = 2 := by grind
  rw [select,extra,two,show batch.limit = 2 from rfl]
  simp
  have side : reps batch s = [0,3] ∨ reps batch s = [3,0] := by
    rcases mem with e|e|e|e
    · exact Or.inr e
    · rw [e] at cmp
      have c := cmp 0 (by simp) (by decide)
      simp [ahead] at c
      grind
    · rw [e] at cmp
      have c := cmp 0 (by simp) (by decide)
      simp [ahead] at c
      grind
    · exact Or.inl e
  rcases side with e|e <;> simp [e,totalScore,diag,bestPair] <;> grind

def Nonneg (s : Score) := ∀ i ∈ four.eligible, 0 ≤ s i

def NoLoss (f : Score → Page) :=
  ∀ s, Nonneg s → totalScore s (select four s) ≤ totalScore s (f s)

theorem no_loss (b : Bool) : NoLoss (policy b) := by
  intro s nn
  rw [policy_total, factor, mode]
  have left := bestPair_dominates s
  have other := bestPair_dominates (right s)
  split
  · rename_i h
    obtain ⟨old,new,_⟩ := gain h.2
    have bd (i : Nat) (hi : i < 4) := h.2.2 i hi
    have b0 := bd 0 (by decide)
    have b1 := bd 1 (by decide)
    have b2 := bd 2 (by decide)
    have b3 := bd 3 (by decide)
    have n1 : 0 ≤ right s 1 := nn 5 (by decide)
    have n2 : 0 ≤ right s 2 := nn 6 (by decide)
    rw [old,new]
    have cap : totalScore (right s) (bestPair (right s)) ≤ s 2 - s 3 := by
      rw [bestPair]
      split <;> split <;> simp [totalScore] <;> grind
    simp [block,edge,totalScore] at cap other ⊢
    grind
  · rw [block_sum]
    grind

end ThreadChoice.Four
