import GuardProof

/-!
The public scoring path passes raw binary64 encodings to `rescore_pair`.
The first theorem proves the change happens whenever the guards pass.
The second covers all four 64-bit inputs, including invalid encodings.
-/

open Aeneas Aeneas.Std Result

namespace rounding

/-- All eligible pairs are adjusted. The old leader keeps the new high
score exactly when `keep` is set. -/
theorem rescore_pair_valid (old low high proposed : U64) (keep : Bool)
    (hl : 0 < low.val) (hlo : low.val ≤ old.val)
    (hoh : old.val < high.val) (hh : high.val < 0x7ff0000000000000)
    (hp : proposed.val < 0x7ff0000000000000) :
    ∃ down : U64, rescore_pair old low high proposed keep =
      ok ((if keep then high else down), (if keep then down else high)) ∧
      down.val < low.val ∧ low.val - down.val ≤ allowance high.val old.val low.val ∧
      (proposed.val < low.val → low.val - proposed.val ≤ allowance high.val old.val low.val →
        down = proposed) := by
  obtain ⟨down, hrun, hlt, hcost, hsame⟩ :=
    guarded_score_spec high old low proposed hl hlo hoh hh
  refine ⟨down, ?_, hlt, hcost, hsame⟩
  have hh' : ¬ high ≥ 9218868437227405312#u64 := Nat.not_le_of_lt hh
  have hp' : ¬ proposed ≥ 9218868437227405312#u64 := Nat.not_le_of_lt hp
  have hoh' : ¬ high ≤ old := Nat.not_le_of_lt hoh
  have hlo' : ¬ old < low := Nat.not_lt_of_le hlo
  have hl' : low ≠ 0#u64 := UScalar.neq_to_neq_val.mpr (Nat.ne_of_gt hl)
  unfold rescore_pair
  rw [ite_eq_right hh', ite_eq_right hp', ite_eq_right hoh', ite_eq_right hlo',
    ite_eq_right hl', hrun, bind_ok]
  cases keep <;> rfl

/-- The Rust pair decision always returns, even on arbitrary bit patterns.
The only alternative to the proved change is to leave both scores alone. -/
theorem rescore_pair_spec (old low high proposed : U64) (keep : Bool) :
    ∃ a b, rescore_pair old low high proposed keep = ok (a, b) ∧
      ((a = old ∧ b = low) ∨ (0 < low.val ∧ low.val ≤ old.val ∧
        old.val < high.val ∧ high.val < 0x7ff0000000000000 ∧
        ∃ down : U64, down.val < low.val ∧
          low.val - down.val ≤ allowance high.val old.val low.val ∧
          a = (if keep then high else down) ∧ b = (if keep then down else high))) := by
  by_cases eligible : 0 < low.val ∧ low.val ≤ old.val ∧ old.val < high.val ∧
      high.val < 0x7ff0000000000000 ∧ proposed.val < 0x7ff0000000000000
  · rcases eligible with ⟨hl, hlo, hoh, hh, hp⟩
    obtain ⟨down, hrun, hlt, hcost, _⟩ :=
      rescore_pair_valid old low high proposed keep hl hlo hoh hh hp
    exact ⟨_, _, hrun, Or.inr ⟨hl, hlo, hoh, hh, down, hlt, hcost, rfl, rfl⟩⟩
  · refine ⟨old, low, ?_, Or.inl ⟨rfl, rfl⟩⟩
    unfold rescore_pair
    split; · rfl
    split; · rfl
    split; · rfl
    split; · rfl
    split; · rfl
    rename_i hh hp hoh hlo hl
    have h₀ : low.val ≠ 0 := UScalar.neq_to_neq_val.mp hl
    exact False.elim (eligible ⟨Nat.pos_of_ne_zero h₀, Nat.le_of_not_lt hlo,
      Nat.lt_of_not_ge hoh, Nat.lt_of_not_ge hh, Nat.lt_of_not_ge hp⟩)

end rounding
