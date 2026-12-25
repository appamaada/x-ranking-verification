import Proof.Upgrade

/-!
Preservation across arbitrary own-author raises. A left-block raise can
turn the right override on or off. At any endpoint with an override,
both selected left scores beat *every* right score. A right-block raise
can only turn an active override off, in which case the improver wins
the highest score in that block.
-/
namespace ThreadChoice.Four
open Monotone

variable {s t : Score} {a : Nat} {b : Bool}

private theorem diag_same (same : ∀ i, i < 4 → t i = s i) : diag t = diag s := by
  simp [diag,same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)]

private theorem above (tr : Trigger s) (ha : a < 2) (i : Nat) (hi : i < 4) :
    right s i < s (edge (diag s) a) := by
  have bound := tr.2 i hi
  rw [(gain tr).2.2]
  obtain ⟨⟨eq,lt,nn,gt⟩,_⟩ := tr
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl|rfl <;> simp [edge] <;> grind

private theorem left_safe (ha : a < 2) (inc : ∀ i, s i ≤ t i)
    (fixed : ∀ i, four.author i ≠ a → t i = s i) (b : Bool) :
    s (pick b s a) ≤ t (pick b t a) ∧
    ∀ j, j < 4 → ahead t (pick b t j) (pick b t a) → ahead s (pick b s j) (pick b s a) := by
  have same : ∀ i, i < 4 → right t i = right s i :=
    fun i hi => fixed (i+4) (by simp [four]; omega)
  have change : LocalChange s t a := ⟨fun i _ => inc i, fun i _ ne => fixed i ne⟩
  obtain ⟨up,prev⟩ := diag_safe ha change
  simp only [pick,ha,↓reduceIte]
  refine ⟨up,?_⟩
  intro j hj
  by_cases small : j < 2
  · simpa only [small,↓reduceIte] using prev j small
  simp only [small,↓reduceIte]
  let i := edge (mode b t) (j-2)
  have hi : i < 4 := (edge_auth _ (show j-2 < 2 by omega)).2
  have tie := same i hi
  have id := (edge_auth (diag t) ha).2
  intro now
  have lt : t (edge (diag t) a) < right t i := by
    change ahead t (i+4) (edge (diag t) a) at now
    unfold ahead at now
    change t (edge (diag t) a) < t (i+4)
    exact now.resolve_right (by omega)
  have off : ¬ Trigger t := by
    intro ht
    have := above ht ha i hi
    grind
  have oldoff : ¬ Trigger s := by
    intro hs
    have := above hs ha i hi
    grind
  have equal : mode b t = mode b s := by simp [mode,off,oldoff,diag_same same]
  apply Or.inl
  rw [← equal]
  change s (edge (diag s) a) < right s i
  grind

private theorem mode_safe (hc : a < 2) (h : LocalChange (right s) (right t) a)
    (same : ∀ i, i < 4 → t i = s i) :
    LocalSafe (right s) (right t) a (mode b s) (mode b t) := by
  have e0 := same 0 (by decide)
  have e1 := same 1 (by decide)
  have e2 := same 2 (by decide)
  have e3 := same 3 (by decide)
  have back : Trigger t → Trigger s := by
    rintro ⟨left,low⟩
    refine ⟨by grind,?_⟩
    intro i hi
    have := low i hi
    have := h.1 i hi
    grind
  unfold mode
  split
  · rename_i active
    split
    · exact fixed_safe hc h false
    · rename_i inactive
      refine exit_safe hc h false _ active.2.2 ?_
      intro low
      apply inactive
      obtain ⟨on,good,_⟩ := active
      refine ⟨on, by grind, ?_⟩
      rw [e2,e3]
      exact low
  · rename_i inactive
    have off : ¬ (b = true ∧ Trigger t) := fun h' => inactive ⟨h'.1,back h'.2⟩
    rw [ite_eq_right off]
    exact diag_safe hc h

private theorem right_safe (ha : 2 ≤ a) (lt : a < 4) (inc : ∀ i, s i ≤ t i)
    (fixed : ∀ i, four.author i ≠ a → t i = s i) (b : Bool) :
    s (pick b s a) ≤ t (pick b t a) ∧
    ∀ j, j < 4 → ahead t (pick b t j) (pick b t a) → ahead s (pick b s j) (pick b s a) := by
  have same : ∀ i, i < 4 → t i = s i := fun i _ => fixed i (by simp [four]; omega)
  have change : LocalChange (right s) (right t) (a-2) :=
    ⟨fun i _ => inc (i+4), fun i _ ne => fixed (i+4) (by simp [four]; omega)⟩
  obtain ⟨up,prev⟩ := mode_safe (b := b) (by omega) change same
  simp only [pick,show ¬ a < 2 by omega,↓reduceIte]
  refine ⟨up,?_⟩
  intro j hj
  by_cases small : j < 2
  · have eq := same _ (edge_auth (diag s) small).2
    have id := (edge_auth (diag s) small).2
    simp only [small,↓reduceIte,diag_same same,ahead,eq]
    unfold right at up
    grind
  · simpa [small,ahead,right] using prev (j-2) (by omega)

/-- Validity, every prefix, and both forms of protection for either policy.
This proof works for arbitrary rational score profiles. -/
theorem policy_safe (b : Bool) : Safe (policy b) := by
  apply wrap (pick b) (owner b)
  · exact fun s => ((tier_iff _ _).mp (policy_tier b s)).1.1
  intro s t a ha inc fixed
  by_cases small : a < 2
  · exact left_safe small inc fixed b
  · exact right_safe (by omega) ha inc fixed b

end ThreadChoice.Four
