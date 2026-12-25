import Std

/-!
The witness has k authors and k threads. Author i posts on thread i and
thread (i + 1) % k. A full page covering all k authors picks one incident
thread for each author and never picks a thread twice. We compare functions
only on the author indices 0 through k − 1.
-/
namespace ThreadChoice.Cycle

def Perfect (k : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i < k → f i = i ∨ f i = (i + 1) % k) ∧
  (∀ i j, i < k → j < k → f i = f j → i = j)

/-- Once an author chooses the next thread, its usual owner must also
choose the next thread. Continue until the last author. -/
private theorem propagate {k : Nat} {f : Nat → Nat} (h : Perfect k f)
    {i : Nat} (start : f i = (i + 1) % k) :
    ∀ j, i ≤ j → j < k → f j = (j + 1) % k := by
  intro j
  induction j with
  | zero =>
    intro le _
    have : i = 0 := by omega
    exact this ▸ start
  | succ j ih =>
    intro le lt
    by_cases atStart : i = j + 1
    · exact atStart ▸ start
    have prev := ih (by omega) (by omega)
    rw [Nat.mod_eq_of_lt lt] at prev
    rcases h.1 (j + 1) lt with stay | shift
    · have := h.2 j (j + 1) (by omega) lt (prev.trans stay.symm)
      omega
    · exact shift

private theorem next_injective {k i j : Nat} (hi : i < k) (hj : j < k)
    (eq : (i + 1) % k = (j + 1) % k) : i = j := by
  by_cases a : i + 1 = k
  · rw [a, Nat.mod_self] at eq
    by_cases b : j + 1 = k
    · omega
    · rw [Nat.mod_eq_of_lt (by omega : j + 1 < k)] at eq
      omega
  · rw [Nat.mod_eq_of_lt (by omega : i + 1 < k)] at eq
    by_cases b : j + 1 = k
    · rw [b, Nat.mod_self] at eq
      omega
    · rw [Nat.mod_eq_of_lt (by omega : j + 1 < k)] at eq
      omega

/-- All authors stay or all shift. The converse verifies both choices. -/
theorem perfect_iff {k : Nat} {f : Nat → Nat} (hk : 2 ≤ k) :
    Perfect k f ↔ (∀ i, i < k → f i = i) ∨ (∀ i, i < k → f i = (i + 1) % k) := by
  constructor
  · intro h
    rcases h.1 0 (by omega) with fixed | next
    · left
      intro i hi
      rcases h.1 i hi with stay | shift
      · exact stay
      · have wrap := propagate h shift (k - 1) (by omega) (by omega)
        rw [show k - 1 + 1 = k by omega, Nat.mod_self] at wrap
        have := h.2 (k - 1) 0 (by omega) (by omega) (wrap.trans fixed.symm)
        omega
    · exact .inr fun j hj => propagate h next j (Nat.zero_le j) hj
  · rintro (stay | shift)
    · refine ⟨fun i hi => .inl (stay i hi), ?_⟩
      intro i j hi hj eq
      rwa [stay i hi, stay j hj] at eq
    · refine ⟨fun i hi => .inr (shift i hi), ?_⟩
      intro i j hi hj eq
      rw [shift i hi, shift j hj] at eq
      exact next_injective hi hj eq

/-- Witness each matching and distinguish them at author zero. -/
theorem both_possible {k : Nat} (hk : 2 ≤ k) :
    Perfect k (fun i => i) ∧ Perfect k (fun i => (i + 1) % k) ∧
    (0 : Nat) ≠ (0 + 1) % k := by
  refine ⟨(perfect_iff hk).mpr (.inl fun _ _ => rfl),
    (perfect_iff hk).mpr (.inr fun _ _ => rfl), ?_⟩
  rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < k)]
  decide

end ThreadChoice.Cycle
