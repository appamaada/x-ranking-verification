import Rounding

/-!
Verification of the unsigned binary64 score guard extracted by Charon and Aeneas.
Every calculation in the extracted function is checked, including the early return
that prevents overflow when doubling the remaining budget.
-/

open Aeneas Aeneas.Std Result WP
namespace rounding

/-- Number of steps available at the spacing just above the old lower score. -/
def budget (high old low : Nat) : Nat :=
  (high - old) + (high - max old (max 2 (low / 2^52 + 1) * 2^52))

/-- Once a lower binade is reached, steps there cost at most half as much. -/
def allowance (high old low : Nat) : Nat :=
  budget high old low + (budget high old low -
    (low - (if low / 2^52 < 2 then 0 else low / 2^52 * 2^52)))

private theorem ok_of_spec {a : Result U64} {p : U64 → Prop} (h : WP.spec a p) :
    ∃ v, a = ok v ∧ p v := by
  cases a <;> simp_all only [spec_ok, spec_vis, spec_div, Result.ok.injEq, exists_eq_left']

private theorem u64_max : U64.max = 18446744073709551615 := by
  simp [U64.max, U64.numBits]

private theorem diff (a b : U64) :
    (if a > b then a - b else ok 0#u64) ⦃ r => r.val = a.val - b.val ⦄ := by
  split
  · apply spec_mono (U64.sub_spec (x := a) (y := b) (by scalar_tac))
    exact fun _ h => h.1
  · rw [spec_ok]; scalar_tac

private theorem cap (low proposed : U64) (hl : 0 < low.val) :
    (if proposed < low then ok proposed else low - 1#u64) ⦃ down =>
      down.val < low.val ∧ (proposed.val < low.val → down = proposed) ⦄ := by
  split
  · rw [spec_ok]; exact ⟨by scalar_tac, fun _ => rfl⟩
  · apply spec_mono (U64.sub_spec (x := low) (y := 1#u64) (by scalar_tac))
    intro down h
    exact ⟨by scalar_tac, fun h => False.elim (by scalar_tac)⟩

set_option maxHeartbeats 1500000 in
/-- The actual Rust guard succeeds, strictly lowers the old discounted score,
respects the allowed distance and leaves every feasible proposal intact. -/
theorem guarded_score_spec (high old low proposed : U64)
    (hl : 0 < low.val) (hlo : low.val ≤ old.val)
    (hoh : old.val < high.val) (hh : high.val < 0x7ff0000000000000) :
    ∃ k, guarded_score high old low proposed = ok k ∧ k.val < low.val ∧
      low.val - k.val ≤ allowance high.val old.val low.val ∧
      (proposed.val < low.val → low.val - proposed.val ≤ allowance high.val old.val low.val →
        k = proposed) := by
  apply ok_of_spec
  unfold guarded_score
  apply spec_bind (U64.div_spec low (y := 4503599627370496#u64) (by decide))
  intro i hi
  change i.val = low.val / 4503599627370496 at hi
  apply spec_bind (U64.add_spec (x := i) (y := 1#u64) (by
    rw [u64_max]; change i.val + 1 ≤ _; omega))
  intro j hj
  change j.val = i.val + 1 at hj
  apply spec_bind (U64.mul_spec (x := j) (y := 4503599627370496#u64) (by
    rw [u64_max]; change j.val * 4503599627370496 ≤ _; omega))
  intro next hn
  change next.val = j.val * 4503599627370496 at hn
  apply spec_bind (U64.mul_spec (x := 2#u64) (y := 4503599627370496#u64) (by
    rw [u64_max]; decide))
  intro two ht
  change two.val = 9007199254740992 at ht
  refine spec_bind (Pₘ := fun b : U64 =>
    b.val = max 2 (low.val / 2^52 + 1) * 2^52) ?_ ?_
  · change (if next < two then ok two else ok next) ⦃ r =>
      r.val = max 2 (low.val / 4503599627370496 + 1) * 4503599627370496 ⦄
    rw [← hi, ← hj]
    split
    · rename_i hnt
      change next.val < two.val at hnt
      rw [spec_ok, max_eq_left (show j.val ≤ 2 by omega)]
      exact ht
    · rename_i hnt
      change ¬ next.val < two.val at hnt
      rw [spec_ok, max_eq_right (show 2 ≤ j.val by omega)]
      exact hn
  intro boundary hb
  refine spec_bind (Pₘ := fun s : U64 => s.val = max old.val boundary.val) ?_ ?_
  · split <;> rw [spec_ok] <;> simp only [gt_iff_lt, UScalar.lt_equiv] at * <;> omega
  intro start hs
  apply spec_bind (diff high start)
  intro extra he
  apply spec_bind (U64.sub_spec (x := high) (y := old) (Nat.le_of_lt hoh))
  rintro delta ⟨hd, _⟩
  apply spec_bind (U64.add_spec (x := delta) (y := extra) (by rw [u64_max]; omega))
  intro b h
  have bval : b.val = budget high.val old.val low.val := by
    unfold budget
    rw [h, hd, he, hs, hb]
  have bpos : 0 < b.val := by omega
  apply spec_bind (cap low proposed hl)
  rintro down ⟨hdlt, hsame⟩
  split
  · rw [spec_ok]
    refine ⟨hdlt, ?_, fun h _ => hsame h⟩
    unfold allowance
    rename_i hbge
    change low.val ≤ b.val at hbge
    omega
  rename_i hsmall
  change ¬ low.val ≤ b.val at hsmall
  refine spec_bind (Pₘ := fun f : U64 =>
    f.val = if low.val / 2^52 < 2 then 0 else low.val / 2^52 * 2^52) ?_ ?_
  · split
    · rw [spec_ok]
      rename_i hlt
      change low.val < two.val at hlt
      change 0 = _
      rw [ite_eq_left (by omega)]
    · rename_i hge
      change ¬ low.val < two.val at hge
      apply spec_mono (U64.mul_spec (x := i) (y := 4503599627370496#u64) (by
        rw [u64_max]; change i.val * 4503599627370496 ≤ _; omega))
      intro f hf
      rw [ite_eq_right (by omega)]
      change f.val = i.val * 4503599627370496 at hf
      rw [hi] at hf
      exact hf
  intro first hf
  have first_le : first.val ≤ low.val := by split at hf <;> omega
  apply spec_bind (U64.sub_spec (x := low) (y := first) first_le)
  rintro distance ⟨hdist, _⟩
  apply spec_bind (diff b distance)
  intro more hmore
  apply spec_bind (U64.add_spec (x := b) (y := more) (by rw [u64_max]; omega))
  intro limit hlimit
  have lval : limit.val = allowance high.val old.val low.val := by
    unfold allowance
    rw [hlimit, hmore, hdist, hf, bval]
  apply spec_bind (U64.sub_spec (x := low) (y := down) (Nat.le_of_lt hdlt))
  rintro cost ⟨hcost, _⟩
  split
  · rename_i hgt
    change limit.val < cost.val at hgt
    apply spec_mono (U64.sub_spec (x := low) (y := limit) (by omega))
    rintro k ⟨hk, _⟩
    refine ⟨by omega, by omega, ?_⟩
    intro hp hfits
    have := hsame hp
    subst down
    omega
  · rename_i hle
    change ¬ limit.val < cost.val at hle
    rw [spec_ok]
    exact ⟨hdlt, by omega, fun h _ => hsame h⟩

end rounding
