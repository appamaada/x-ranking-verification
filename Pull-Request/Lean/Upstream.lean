import ReplyParadox.Binary64

/-!
# Can the topic-feed penalties turn a fresh positive score into zero?

Model of offset_score for X’s published defaults (303c941) and other weights.
We start at the already rounded, signed input to offset_score. No bounds
or independence assumptions on the prediction heads are needed. All values
are in units of t = 2⁻¹⁰⁷⁴. Nearest permits either choice at exact midpoints,
so the bounds also cover ties to even. This models the arithmetic by hand.
-/
namespace Upstream
open ReplyParadox.Binary64

set_option exponentiation.threshold 2048

def inf : Nat := 0x7ff0000000000000
def v (k : Nat) : Int := units k
def scale : Int := (2^1074 : Nat)

/-- Both signs of every finite binary64 magnitude, identifying ±0. -/
def Finite (z : Int) : Prop := ∃ k, k < inf ∧ (z = v k ∨ z = -v k)

/-- z rounds n/d in units of t. The distance comparison clears denominators. -/
def Nearest (n d z : Int) : Prop :=
  0 < d ∧ Finite z ∧ ∀ y, Finite y → (z*d - n).natAbs ≤ (y*d - n).natAbs

private theorem posFinite {k : Nat} (h : k < inf) : Finite (v k) :=
  ⟨k, h, Or.inl rfl⟩

private theorem below {z : Int} {k : Nat} (hz : Finite z) (lt : z < v k) :
    z ≤ v (k-1) := by
  obtain ⟨j, _, rfl | rfl⟩ := hz
  · have h : j < k := by
      refine Classical.byContradiction fun h => ?_
      have := units_le (a := k) (b := j) (by omega)
      unfold v at *
      omega
    exact Int.ofNat_le.mpr (units_le (by omega))
  · unfold v
    omega

private theorem Nearest.positive {n d z : Int} (r : Nearest n d z) (hz : 0 < z) :
    0 < n := by
  have cmp := r.2.2 0 ⟨0, by decide, Or.inl (by decide)⟩
  have := Int.mul_pos hz r.1
  rw [Int.zero_mul] at cmp
  omega

/-- Above the lower midpoint of a given encoding, rounding cannot go below it. -/
private theorem Nearest.lower {n d z : Int} {k : Nat} (r : Nearest n d z)
    (hk : k < inf) (mid : v (k-1)*d + v k*d < 2*n) : v k ≤ z := by
  refine Classical.byContradiction fun h => ?_
  have lt : z < v k := by omega
  have a := Int.mul_le_mul_of_nonneg_right (below r.2.1 lt) (Int.le_of_lt r.1)
  have b := Int.mul_lt_mul_of_pos_right lt r.1
  have cmp := r.2.2 _ (posFinite hk)
  omega

/-- A point strictly inside the rounding interval has this nearest value. -/
private theorem inside {n d : Int} {k : Nat} (hk : k < inf) (hd : 0 < d)
    (lo : v (k-1)*d + v k*d < 2*n) (hi : 2*n < v k*d + v (k+1)*d) :
    Nearest n d (v k) := by
  refine ⟨hd, posFinite hk, ?_⟩
  intro y hy
  by_cases lt : y < v k
  · have a := Int.mul_le_mul_of_nonneg_right (below hy lt) (Int.le_of_lt hd)
    have b := Int.mul_lt_mul_of_pos_right lt hd
    omega
  by_cases eq : y = v k
  · subst y; exact Nat.le_refl _
  have gt : v k < y := by omega
  have step : v (k+1) ≤ y := by
    refine Classical.byContradiction fun bad => ?_
    have := below hy (k := k+1) (by omega)
    rw [Nat.add_sub_cancel] at this
    omega
  have a := Int.mul_le_mul_of_nonneg_right step (Int.le_of_lt hd)
  have b := Int.mul_lt_mul_of_pos_right gt hd
  omega

-- These three bit patterns are checked against the pinned Rust defaults by upstream.rs.
def negative : Nat := 0x40781d1eb851eb85  -- magnitude of the negative weight sum
def total : Nat := 0x407c84a3d70a3d70
def offset : Nat := 0x3f50624dd2f1a9fc   -- 0.001

/-- For negative raw scores, the division and multiplication round separately.
    Multiplication divides by scale and division multiplies by scale because
    each operand already counts units of t. N and T encode the magnitude of
    the negative weight sum and the positive total weight respectively. -/
def OffsetScore (N T : Nat) (raw score : Int) : Prop :=
  N < inf ∧ 0 < T ∧ T < inf ∧ Finite raw ∧
  if raw < 0 then
    ∃ sum q, Nearest (raw + v N) 1 sum ∧
      Nearest (sum * scale) (v T) q ∧ Nearest (q * v offset) scale score
  else Nearest (raw + v offset) 1 score

/-- Check successively lower midpoints for the sum, quotient and result.
    Positive cancellation at N leaves at least the distance to its predecessor. -/
private theorem bound {N T g q m : Nat} {raw score : Int}
    (r : OffsetScore N T raw score) (hs : 0 < score)
    (fg : g < inf) (fq : q < inf) (fm : m < inf)
    (addMid : v (g-1) + v g < 2 * (v N - v (N-1)))
    (divMid : (v (q-1) + v q) * v T < 2 * (v g * scale))
    (mulMid : v (m-1) * scale + v m * scale < 2 * (v q * v offset))
    (posMid : v (m-1) + v m < 2 * v offset) : v m ≤ score := by
  obtain ⟨_, _, _, finite, r⟩ := r
  split at r
  · obtain ⟨sum, quot, add, div, mul⟩ := r
    have hq := Int.lt_of_mul_lt_mul_right
      (show 0 * v offset < quot * v offset by rw [Int.zero_mul]; exact mul.positive hs)
      (by decide)
    have hsum := Int.lt_of_mul_lt_mul_right
      (show 0 * scale < sum * scale by rw [Int.zero_mul]; exact div.positive hq)
      (by decide)
    have positive := add.positive hsum
    have neg : Finite (-raw) := by
      obtain ⟨j, hj, rfl | rfl⟩ := finite
      · exact ⟨j, hj, Or.inr rfl⟩
      · exact ⟨j, hj, Or.inl (Int.neg_neg _)⟩
    have hprev := below neg (k := N) (by omega)
    have a : v g ≤ sum := add.lower fg (by omega)
    have b : v q ≤ quot := by
      apply div.lower fq
      rw [Int.add_mul] at divMid
      have := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ scale by decide)
      omega
    apply mul.lower fm
    have := Int.mul_le_mul_of_nonneg_right b (show 0 ≤ v offset by decide)
    omega
  · exact r.lower fm (by omega)

def gap : Nat := 0x3d30000000000000  -- 2⁻⁴⁴
def quotient : Nat := 0x3ca1f41836fb8a29
def minimum : Nat := 0x3c0262669eb3c0ad

theorem offset_lower {raw score : Int}
    (r : OffsetScore negative total raw score) (hs : 0 < score) : v minimum ≤ score :=
  bound (g := gap) (q := quotient) r hs (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The bound is attained at the adjacent finite raw score, with no ties. -/
theorem offset_attained :
    OffsetScore negative total (-v (negative-1)) (v minimum) ∧ 0 < v minimum := by
  refine ⟨⟨by decide, by decide, by decide, ⟨negative-1, by decide, Or.inr rfl⟩, ?_⟩, by decide⟩
  rw [ite_eq_left (by decide)]
  refine ⟨v gap, v quotient, ?_, ?_, ?_⟩ <;>
    exact inside (by decide) (by decide) (by decide) (by decide)

-- Biased exponent e and zero fraction represent 2^(e-1023) for 1 ≤ e ≤ 2046.
def power (e : Nat) : Nat := e * block

/-- Allow weight changes over a wide range. If N ≥ 2⁻⁴⁷⁸, the smallest
    positive spacing below N is at least 2⁻⁵³¹. With T ≤ 2⁴⁷⁸, the quotient
    is at least 2⁻¹⁰⁰⁹, leaving ≥ 2⁻¹⁰¹⁹ after the offset factor. -/
theorem wide_lower {N T : Nat} {raw score : Int}
    (hn : power 545 ≤ N) (ht : T ≤ power 1501)
    (r : OffsetScore N T raw score) (hs : 0 < score) : v (power 4) ≤ score := by
  apply bound (g := power 492) (q := power 14) r hs
    (by decide) (by decide) (by decide) _ _ (by decide) (by decide)
  · have stepBound := step_le (Nat.sub_le_sub_right hn 1)
    have hpos : 0 < power 545 := by decide
    have eq := units_succ (N-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at eq
    have mid : units (power 492 - 1) + units (power 492) < 2 * step (power 545 - 1) := by decide
    unfold v
    omega
  · have le : v T ≤ v (power 1501) := Int.ofNat_le.mpr (units_le ht)
    exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left le (by decide)) (by decide)

/-- A fresh offset result (including re-offsetting after a bonus), or a
    cold-start lift to the larger of two existing values. Copying a stored
    weighted score exactly preserves its derivation. An arbitrary precomputed
    score need not have one. -/
inductive Base (N T : Nat) : Int → Prop
  | fresh {raw s} : OffsetScore N T raw s → Base N T s
  | lift {a b} : Base N T a → Base N T b → Base N T (max a b)

private theorem Base.origin {N T : Nat} {s : Int} (base : Base N T s) :
    ∃ raw, OffsetScore N T raw s := by
  induction base with
  | fresh r => exact ⟨_, r⟩
  | @lift a b _ _ ha hb =>
    by_cases h : a ≤ b
    · rw [Int.max_eq_right h]; exact hb
    · rw [Int.max_eq_left (by omega : b ≤ a)]; exact ha

/-- Both products round separately, as in PostFusionMultiplier.apply.
    Bounds concern the actual multipliers after their computation. -/
def Topic (s final : Int) : Prop :=
  ∃ diversity factor intermediate,
    scale ≤ 4 * diversity ∧ scale ≤ 2 * factor ∧
    Nearest (s * diversity) scale intermediate ∧
    Nearest (intermediate * factor) scale final

private theorem topic_bound {s final : Int} {m a b : Nat}
    (start : v m ≤ s) (run : Topic s final) (fa : a < inf) (fb : b < inf)
    (firstMid : v (a-1) * scale + v a * scale < 2 * (v m * (scale / 4)))
    (secondMid : v (b-1) * scale + v b * scale < 2 * (v a * (scale / 2))) :
    v b ≤ final := by
  obtain ⟨diversity, factor, intermediate, hd, ht, first, second⟩ := run
  have inter : v a ≤ intermediate := by
    apply first.lower fa
    have := Int.mul_le_mul start (show scale / 4 ≤ diversity by omega)
      (by decide) (Int.le_trans (Int.natCast_nonneg _) start)
    omega
  apply second.lower fb
  have := Int.mul_le_mul inter (show scale / 2 ≤ factor by omega)
    (by decide) (Int.le_trans (Int.natCast_nonneg _) inter)
  omega

def quarter : Nat := 0x3be262669eb3c0ad
def eighth : Nat := 0x3bd262669eb3c0ad

theorem topic_lower {s final : Int}
    (base : Base negative total s) (hs : 0 < s) (run : Topic s final) :
    v eighth ≤ final := by
  obtain ⟨_, r⟩ := base.origin
  exact topic_bound (a := quarter) (offset_lower r hs) run
    (by decide) (by decide) (by decide) (by decide)

/-- Even with these overrides, the final score is at least the smallest
    positive *normal* binary64 value, 2⁻¹⁰²². -/
theorem topic_normal {N T : Nat} {s final : Int}
    (hn : power 545 ≤ N) (ht : T ≤ power 1501)
    (base : Base N T s) (hs : 0 < s) (run : Topic s final) : v block ≤ final := by
  obtain ⟨_, r⟩ := base.origin
  exact topic_bound (a := power 2) (wide_lower hn ht r hs) run
    (by decide) (by decide) (by decide) (by decide)

end Upstream
