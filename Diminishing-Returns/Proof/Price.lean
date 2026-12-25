import Std

/-!
Two conversation threads, two places. The first thread offers Sacha's original x
or Ada's reply a. The second offers only Sacha's reply y. All inputs are
standalone scores. A page is identified by its set, regardless of display order.
-/
namespace Diminishing.Price

inductive Page where
  | both   -- Sacha x and y
  | split  -- Ada a and Sacha y
  deriving DecidableEq, Repr
open Page

def value (d x a y : Rat) : Page → Rat
  | both => if y ≤ x then x + d*y else y + d*x
  | split => a + y

def best (x y : Rat) : Page → Rat
  | both => max x y
  | split => y

/-- Sacha's original has raw score x. His other reply has raw score y/w.
The diversity slot is assigned by raw score. Ada has no competitor within
her own author group. Ties here favor the original. The bad cases are strict. -/
def published (d w x a y : Rat) : Page :=
  if a ≤ (if y/w ≤ x then x else d*x) then both else split

abbrev Rule := Rat → Rat → Rat → Page

/-- Only one part of author protection. This deliberately allows arbitrary ordering. -/
def ProtectsBest (f : Rule) : Prop :=
  ∀ x a y z : Rat, 0 ≤ x → 0 ≤ a → 0 ≤ y → y ≤ z →
    best x y (f x a y) ≤ best x z (f x a z)

/-- The policy used for the lower bound always displays Sacha first,
then Ada if selected. These conditions also protect rank and visibility.
When Ada appears her only candidate is a. -/
def Safe (f : Rule) : Prop :=
  (∀ x u a y z : Rat, 0 ≤ x → x ≤ u → 0 ≤ a → 0 ≤ y → y ≤ z →
    best x y (f x a y) ≤ best u z (f u a z)) ∧
  (∀ x a b y : Rat, 0 ≤ x → 0 ≤ a → a ≤ b → 0 ≤ y →
    f x a y = split → f x b y = split)

def Matches (d w t : Rat) (f : Rule) : Prop :=
  ∀ x a y : Rat, 0 ≤ x → 0 ≤ a → 0 ≤ y →
    t * value d x a y (published d w x a y) ≤ value d x a y (f x a y)

theorem sample :
    published (5/8) (3/4) 56 45 24 = both ∧
    published (5/8) (3/4) 56 45 48 = split ∧
    value (5/8) 56 45 24 both = 71 ∧ value (5/8) 56 45 24 split = 69 ∧
    value (5/8) 56 45 48 both = 86 ∧ value (5/8) 56 45 48 split = 93 ∧
    best 56 24 both = 56 ∧ best 56 48 split = 48 := by decide +kernel

/-- Any target above the quadratic boundary fails even against the
published baseline. We use only positive inputs and strict comparisons. -/
theorem ceiling {d w t : Rat} (hd : 0 ≤ d) (hw : 0 < w) (hw' : w < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (gap : 1 + d < t * (1+t))
    (f : Rule) (safe : ProtectsBest f) : ¬ Matches d w t f := by
  intro good
  have ht2 := Rat.mul_le_mul_of_nonneg_left ht' ht
  have dt : d < t := by grind
  let e := min (min w (1-w)) (min (t-d) (t*(1+t)-(1+d))) / 4
  have he : 0 < e ∧ e < w ∧ w < 1-e ∧ 2*e < t-d ∧
      3*e < t*(1+t)-(1+d) := by
    unfold e
    simp only [Rat.min_def]
    split <;> split <;> split <;> grind
  let a := t - 2*e
  have da : d < a := by unfold a; grind
  have aa : 0 ≤ a := by grind
  have al : a < 1 := by unfold a; grind
  have ew : e/w < 1 := (Rat.div_lt_iff hw).mpr (by grind)
  have we : 1 < (1-e)/w := (Rat.lt_div_iff hw).mpr (by grind)
  have old : published d w 1 a e = both := by
    simp [published, Rat.le_of_lt ew, Rat.le_of_lt al]
  have new : published d w 1 a (1-e) = split := by
    simp [published, show ¬ (1-e)/w ≤ 1 by grind, show ¬ a ≤ d by grind]
  have h₀ := good 1 a e (by decide) aa (Rat.le_of_lt he.1)
  have h₁ := good 1 a (1-e) (by decide) aa (by grind)
  rw [old] at h₀
  rw [new] at h₁
  have de := Rat.mul_nonneg hd (Rat.le_of_lt he.1)
  have tde := Rat.mul_nonneg ht de
  have te := Rat.mul_le_mul_of_nonneg_right ht' (Rat.le_of_lt he.1)
  have first : f 1 a e = both := by
    cases hi : f 1 a e with
    | both => rfl
    | split =>
      rw [hi] at h₀
      simp only [value, ite_eq_left (show e ≤ 1 by grind)] at h₀
      unfold a at h₀
      grind
  have last : f 1 a (1-e) = split := by
    cases hi : f 1 a (1-e) with
    | split => rfl
    | both =>
      rw [hi] at h₁
      simp only [value, ite_eq_left (show 1-e ≤ 1 by grind)] at h₁
      unfold a at h₁
      grind
  have bad := safe 1 a e (1-e) (by decide) aa (Rat.le_of_lt he.1) (by grind)
  rw [first,last] at bad
  simp [best, Rat.max_def, show ¬(1:Rat) ≤ e by grind] at bad
  grind

theorem impossible {d w : Rat} (hd : 0 ≤ d) (hd' : d < 1) (hw : 0 < w)
    (hw' : w < 1) (f : Rule) (safe : ProtectsBest f) : ¬ Matches d w 1 f :=
  ceiling hd hw hw' (by decide) (by decide) (by grind) f safe

/-- Exact, executable cutoff. Avoids taking an irrational square root.
Keep both of Sacha's tweets when Ada's standalone score is small. -/
def cutoff (d : Rat) : Rule := fun x a _ =>
  if a*(a+x) ≤ (1+d)*x*x then both else split

private theorem larger_original {d x u a : Rat} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hx : 0 ≤ x) (xu : x ≤ u) (_ha : 0 ≤ a)
    (lo : a*(a+x) ≤ (1+d)*x*x) : a*(a+u) ≤ (1+d)*u*u := by
  have du := Rat.mul_nonneg hd (show 0 ≤ u+x by grind)
  have ax : a ≤ x := by
    apply Classical.byContradiction; intro h
    have e := Rat.mul_pos (show 0 < a-x by grind) (show 0 < a+2*x by grind)
    have i := Rat.mul_le_mul_of_nonneg_right hd' (Rat.mul_nonneg hx hx)
    grind
  have e := Rat.mul_le_mul_of_nonneg_right (show a ≤ (1+d)*(u+x) by grind)
    (show 0 ≤ u-x by grind)
  grind

theorem cutoff_safe {d : Rat} (hd : 0 ≤ d) (hd' : d ≤ 1) : Safe (cutoff d) := by
  constructor
  · intro x u a y z hx xu ha _ yz
    simp only [cutoff]
    split
    · rename_i h
      rw [ite_eq_left (larger_original hd hd' hx xu ha h)]
      simp only [best, Rat.max_def]
      split <;> split <;> grind
    · split <;> simp only [best, Rat.max_def] <;> grind
  · intro x a b y hx ha ab _ hs
    have e := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+a+x by grind)
    simp [cutoff] at hs ⊢
    grind

private theorem both_bound {d x a t : Rat} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (ok : t*(1+t) ≤ 1+d)
    (lo : a*(a+x) ≤ (1+d)*x*x) : t*(a+x) ≤ (1+d)*x := by
  by_cases z : x = 0
  · subst x
    have : a = 0 := by
      apply Classical.byContradiction; intro h
      have := Rat.mul_pos (show 0 < a by grind) (show 0 < a by grind)
      grind
    simp [this, Rat.zero_add]
  by_cases atx : a ≤ t*x
  · have := Rat.mul_le_mul_of_nonneg_right ok hx
    have := Rat.mul_le_mul_of_nonneg_left atx ht
    grind
  · have h := Rat.mul_le_mul_of_nonneg_right (show t*x ≤ a by grind)
      (show 0 ≤ a+x by grind)
    exact Rat.le_of_mul_le_mul_right (c := x) (by grind) (by grind)

private theorem split_bound {d x a t : Rat} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (ok : t*(1+t) ≤ 1+d)
    (hi : ¬ a*(a+x) ≤ (1+d)*x*x) : t*x ≤ a := by
  apply Classical.byContradiction; intro h
  have j := Rat.mul_le_mul_of_nonneg_right ok (Rat.mul_nonneg hx hx)
  have tx := Rat.mul_nonneg ht hx
  have e := Rat.mul_nonneg (show 0 ≤ t*x-a by grind) (show 0 ≤ t*x+a+x by grind)
  grind

/-- The same rule guarantees all rational fractions on or below the
boundary, even measured against the better of the two assignments. -/
theorem floor {d t : Rat} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ok : t*(1+t) ≤ 1+d)
    {x a y : Rat} (hx : 0 ≤ x) (ha : 0 ≤ a) (hy : 0 ≤ y) (q : Page) :
    t * value d x a y q ≤ value d x a y (cutoff d x a y) := by
  have dx := Rat.mul_nonneg hd hx
  have dy := Rat.mul_nonneg hd hy
  have ty := Rat.mul_le_mul_of_nonneg_right ht' hy
  have tx := Rat.mul_le_mul_of_nonneg_right ht' hx
  have ta := Rat.mul_le_mul_of_nonneg_right ht' ha
  have tdx := Rat.mul_le_mul_of_nonneg_right ht' dx
  have tdy := Rat.mul_le_mul_of_nonneg_right ht' dy
  simp only [cutoff]
  split
  · rename_i lo
    have bound := both_bound hx ha ht ok lo
    cases q with
    | both => simp only [value]; split <;> grind
    | split =>
      simp only [value]
      split
      · rename_i sm
        by_cases dt : d ≤ t
        · have := Rat.mul_nonneg (show 0 ≤ t-d by grind) (show 0 ≤ x-y by grind)
          grind
        · have := Rat.mul_le_mul_of_nonneg_right (show t ≤ d by grind) hy
          have ax : a ≤ x := by
            apply Classical.byContradiction; intro h
            have := Rat.mul_pos (show 0 < a-x by grind) (show 0 < a+2*x by grind)
            have := Rat.mul_le_mul_of_nonneg_right hd' (Rat.mul_nonneg hx hx)
            grind
          grind
      · have := Rat.mul_le_mul_of_nonneg_right ht' (show 0 ≤ y-x by grind)
        grind
  · rename_i hi
    have bound := split_bound hx ha ht ok hi
    have := Rat.mul_le_mul_of_nonneg_right hd' hx
    have := Rat.mul_le_mul_of_nonneg_right hd' hy
    have := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hd' hx) ht
    cases q with
    | both => simp only [value]; split <;> grind
    | split => simp only [value]; grind

/-- Exact decision criterion, including ties and zero standalone scores.
The lower bound is stronger than the baseline comparison. The upper bound
requires only preservation of the improving author's best score. -/
theorem sharp {d w t : Rat} (hd : 0 ≤ d) (hd' : d < 1) (hw : 0 < w)
    (hw' : w < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∃ f, Safe f ∧ Matches d w t f) ↔ t*(1+t) ≤ 1+d := by
  constructor
  · rintro ⟨f,safe,good⟩
    apply Classical.byContradiction; intro gap
    have p : ProtectsBest f := fun x a y z hx ha hy yz =>
      safe.1 x x a y z hx (by grind) ha hy yz
    exact ceiling hd hw hw' ht ht' (by grind) f p good
  · intro ok
    exact ⟨cutoff d, cutoff_safe hd (Rat.le_of_lt hd'),
      fun _ _ _ hx ha hy => floor hd (Rat.le_of_lt hd') ht ht' ok hx ha hy _⟩

end Diminishing.Price
