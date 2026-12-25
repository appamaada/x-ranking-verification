import Std

/-!
# Binary64 scores as nonnegative integers

For a sign-zero, finite IEEE 754 binary64, the unsigned bit pattern `k` is
below `0x7ff0000000000000`. We measure scores in units of the smallest
subnormal, 2⁻¹⁰⁷⁴. All additions in these lemmas are exact. They do not model
rounding in a later floating-point accumulator.

The formula is extended to all natural indices for the arithmetic proofs.
Its binary64 interpretation applies only to finite sign-zero encodings.
-/
namespace ReplyParadox.Binary64

/-- Number of fraction patterns in each exponent block, 2^52. -/
def block : Nat := 4503599627370496

/-- Integer magnitude in units of 2⁻¹⁰⁷⁴. The biased exponent is
`k / block`, and the trailing significand is `k % block`. -/
def units (k : Nat) : Nat :=
  if k / block = 0 then k % block
  else (block + k % block) * 2 ^ (k / block - 1)

/-- Exactly the encodings with sign bit zero and exponent below 2047.
Zero and every positive subnormal are included. -/
theorem finite_fields {k : Nat} : k < 0x7ff0000000000000 ↔
    ∃ e f, e < 2047 ∧ f < block ∧ k = block * e + f := by
  constructor
  · intro h
    exact ⟨k / block, k % block, (Nat.div_lt_iff_lt_mul (by decide : 0 < block)).mpr h,
      Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
  · rintro ⟨e, f, he, hf, rfl⟩
    unfold block at *
    omega

/-- Zero and subnormals have no implicit high bit. -/
theorem units_subnormal {f : Nat} (hf : f < block) : units f = f := by
  simp [units, Nat.div_eq_of_lt hf, Nat.mod_eq_of_lt hf]

/-- At each positive biased exponent the leading 1 is implicit. -/
theorem units_normal {e f : Nat} (he : 0 < e) (hf : f < block) :
    units (block * e + f) = (block + f) * 2 ^ (e - 1) := by
  simp [units, Nat.mul_add_div (by decide : 0 < block),
    Nat.div_eq_of_lt hf, Nat.mod_eq_of_lt hf, Nat.ne_of_gt he]

/-- Distance to the next encoding, measured in the same integer units. -/
def step (k : Nat) : Nat := 2 ^ (k / block - 1)

theorem step_pos (k : Nat) : 0 < step k :=
  Nat.pow_pos (by decide)

theorem step_le {a b : Nat} (h : a ≤ b) : step a ≤ step b :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (Nat.div_le_div_right h) 1)

theorem units_succ (k : Nat) : units (k + 1) = units k + step k := by
  unfold units step
  by_cases same : (k + 1) / block = k / block
  · have frac : (k + 1) % block = k % block + 1 := by unfold block at *; omega
    rw [same, frac]
    split
    · rename_i h
      rw [h]
    · rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
  · have boundary : (k + 1) / block = k / block + 1 := by unfold block at *; omega
    have frac : (k + 1) % block = 0 := by unfold block at *; omega
    have full : k % block + 1 = block := by unfold block at *; omega
    rw [boundary, frac, ite_eq_right (Nat.succ_ne_zero (k / block)), Nat.add_zero, Nat.add_sub_cancel]
    split
    · rename_i h
      rw [h]; simp [full]
    · rename_i h
      have exp : k / block = (k / block - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)).symm
      conv => lhs; arg 2; rw [exp, Nat.pow_succ]
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.add_assoc block, full,
        Nat.add_mul, Nat.mul_two, Nat.mul_add]

theorem units_le {a b : Nat} (h : a ≤ b) : units a ≤ units b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [units_succ]; omega

theorem units_lt {a b : Nat} (h : a < b) : units a < units b := by
  have ha := step_pos a
  have hb := units_le (a := a + 1) h
  rw [units_succ] at hb
  omega

/-- Moving forward by n steps gains at least as much from a higher start. -/
theorem equal_steps {a b : Nat} (h : a ≤ b) (n : Nat) :
    units (a + n) + units b ≤ units a + units (b + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have inc := step_le (Nat.add_le_add_right h n)
    rw [← Nat.add_assoc, ← Nat.add_assoc b, units_succ, units_succ (b + n)]
    omega

theorem pair_sum {oldLow oldHigh newLow newHigh : Nat} (lo : newLow ≤ oldLow)
    (order : oldLow ≤ oldHigh) (hi : oldHigh ≤ newHigh)
    (budget : oldLow - newLow ≤ newHigh - oldHigh) :
    units oldLow + units oldHigh ≤ units newLow + units newHigh := by
  have cmp := equal_steps (Nat.le_trans lo order) (oldLow - newLow)
  rw [Nat.add_sub_of_le lo] at cmp
  exact Nat.le_trans cmp (Nat.add_le_add_left (units_le (by omega)) _)

theorem pair_sum_rat {oldLow oldHigh newLow newHigh : Nat} (lo : newLow ≤ oldLow)
    (order : oldLow ≤ oldHigh) (hi : oldHigh ≤ newHigh)
    (budget : oldLow - newLow ≤ newHigh - oldHigh) :
    (units oldLow : Rat) + units oldHigh ≤ (units newLow : Rat) + units newHigh := by
  rw [← Rat.natCast_add, ← Rat.natCast_add, Rat.natCast_le_natCast]
  exact pair_sum lo order hi budget

/-- First higher encoding at which the adjacent step has doubled.
The first normal exponent, like the subnormal block, still has step one. -/
def boundary (lo : Nat) : Nat := max 2 (lo / block + 1) * block

/-- A safe number of encoding steps to remove from the low score.
Above the first step-size boundary we credit a second step per increment. -/
def budget (lo hi up : Nat) : Nat := up - hi + (up - max hi (boundary lo))

theorem double_step {lo k : Nat} (h : boundary lo ≤ k) :
    step lo + step lo ≤ step k := by
  have cmp : max 2 (lo / block + 1) ≤ k / block :=
    (Nat.le_div_iff_mul_le (by decide : 0 < block)).mpr h
  have power : (lo / block - 1) + 1 ≤ k / block - 1 := by
    generalize lo / block = a, k / block = b at *
    omega
  unfold step
  rw [← Nat.mul_two, ← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) power

theorem loss_bound {down lo : Nat} (h : down ≤ lo) :
    units lo ≤ units down + (lo - down) * step lo := by
  induction h with
  | refl => simp
  | @step n le ih =>
    change down ≤ n at le
    have inc := Nat.mul_le_mul_left (n - down) (step_le (Nat.le_succ n))
    have diff : n + 1 - down = (n - down) + 1 := by omega
    rw [units_succ, diff, Nat.succ_mul]
    have := step_le (Nat.le_succ n)
    omega

theorem gain_bound {lo hi up : Nat} (order : lo ≤ hi) (h : hi ≤ up) :
    units hi + budget lo hi up * step lo ≤ units up := by
  induction h with
  | refl => simp [budget, Nat.sub_eq_zero_of_le (Nat.le_max_left _ _)]
  | @step n le ih =>
    change hi ≤ n at le
    rw [units_succ]
    by_cases crossed : boundary lo ≤ n
    · have cross : max hi (boundary lo) ≤ n := Nat.max_le.mpr ⟨le, crossed⟩
      have diff : budget lo hi (n + 1) = budget lo hi n + 2 := by unfold budget; omega
      rw [diff, Nat.add_mul, Nat.two_mul]
      have := double_step crossed
      omega
    · have pre := Nat.le_max_right hi (boundary lo)
      have diff : budget lo hi (n + 1) = budget lo hi n + 1 := by unfold budget; omega
      rw [diff, Nat.succ_mul]
      have := step_le (Nat.le_trans order le)
      omega

/-- A decrease respecting the two-rate budget is paid for by the increase,
even if the endpoints cross exponent boundaries. -/
theorem pair_sum_budget {oldLow oldHigh newLow newHigh : Nat} (lo : newLow ≤ oldLow)
    (order : oldLow ≤ oldHigh) (hi : oldHigh ≤ newHigh)
    (cost : oldLow - newLow ≤ budget oldLow oldHigh newHigh) :
    units oldLow + units oldHigh ≤ units newLow + units newHigh := by
  have save := gain_bound order hi
  have pay := loss_bound lo
  have bound := Nat.mul_le_mul_right (step oldLow) cost
  omega

theorem pair_sum_budget_rat {oldLow oldHigh newLow newHigh : Nat} (lo : newLow ≤ oldLow)
    (order : oldLow ≤ oldHigh) (hi : oldHigh ≤ newHigh)
    (cost : oldLow - newLow ≤ budget oldLow oldHigh newHigh) :
    (units oldLow : Rat) + units oldHigh ≤ (units newLow : Rat) + units newHigh := by
  rw [← Rat.natCast_add, ← Rat.natCast_add, Rat.natCast_le_natCast]
  exact pair_sum_budget lo order hi cost

/-- Largest key at or below lo where the previous step is cheaper,
or zero if nothing below lo has a smaller step. -/
def lowerBoundary (lo : Nat) : Nat :=
  if lo / block < 2 then 0 else lo / block * block

theorem lowerBoundary_le (lo : Nat) : lowerBoundary lo ≤ lo := by
  unfold lowerBoundary
  split
  · exact Nat.zero_le _
  · exact Nat.div_mul_le_self lo block

theorem lower_step {lo k : Nat} (h : k < lowerBoundary lo) :
    step k + step k ≤ step lo := by
  unfold lowerBoundary at h
  split at h
  · omega
  · rename_i h₂
    have e : k / block < lo / block :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < block)).mpr h
    have h₃ : max 2 (k / block + 1) ≤ lo / block := Nat.max_le.mpr ⟨by omega, e⟩
    exact double_step ((Nat.le_div_iff_mul_le (by decide : 0 < block)).mp h₃)

/-- Below the low score's exponent block every reverse step costs at
most half of a step at the low score itself. -/
theorem cheaper_loss {lo down k : Nat} (lower : down ≤ k) (upper : k ≤ lowerBoundary lo) :
    2 * units k ≤ 2 * units down + (k - down) * step lo := by
  induction lower with
  | refl => simp
  | @step n le ih =>
    change down ≤ n at le
    have cheaper := lower_step (k := n) upper
    have bound := ih (Nat.le_trans (Nat.le_succ n) upper)
    have diff : n + 1 - down = (n - down) + 1 := by omega
    rw [units_succ, diff, Nat.add_mul (n - down), Nat.one_mul]
    omega

/-- Same budget, counting two steps instead of one for each remaining
step of credit after reaching the cheaper region below `lo`. -/
def allowance (lo hi up : Nat) : Nat :=
  budget lo hi up + (budget lo hi up - (lo - lowerBoundary lo))

theorem pair_sum_allowance {oldLow oldHigh newLow newHigh : Nat} (lo : newLow ≤ oldLow)
    (order : oldLow ≤ oldHigh) (hi : oldHigh ≤ newHigh)
    (cost : oldLow - newLow ≤ allowance oldLow oldHigh newHigh) :
    units oldLow + units oldHigh ≤ units newLow + units newHigh := by
  simp only [allowance] at cost
  by_cases cheap : newLow < lowerBoundary oldLow
  · have below := cheaper_loss (Nat.le_of_lt cheap) (Nat.le_refl (lowerBoundary oldLow))
    have above := loss_bound (lowerBoundary_le oldLow)
    have save := gain_bound order hi
    have bound : 2 * (oldLow - lowerBoundary oldLow) + (lowerBoundary oldLow - newLow) ≤
        2 * budget oldLow oldHigh newHigh := by
      have := lowerBoundary_le oldLow
      omega
    have coeff := Nat.mul_le_mul_right (step oldLow) bound
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2] at coeff
    omega
  · exact pair_sum_budget lo order hi (by omega)

theorem pair_sum_allowance_rat {oldLow oldHigh newLow newHigh : Nat} (lo : newLow ≤ oldLow)
    (order : oldLow ≤ oldHigh) (hi : oldHigh ≤ newHigh)
    (cost : oldLow - newLow ≤ allowance oldLow oldHigh newHigh) :
    (units oldLow : Rat) + units oldHigh ≤ (units newLow : Rat) + units newHigh := by
  rw [← Rat.natCast_add, ← Rat.natCast_add, Rat.natCast_le_natCast]
  exact pair_sum_allowance lo order hi cost

end ReplyParadox.Binary64
