import Std

/-! No mixed individual multipliers are needed.

All five tweets are replies, so ordering by raw score is the same as
ordering by standalone score. Thread X offers Sacha's 56 or Ada's 45.
Thread Y offers only Sacha's y. Thread Z offers Ben's 100 or Sacha's z.
There are three slots and at most one tweet per thread. Every full page
contains y. The four constructors below exhaust its other two choices.
-/
namespace Diminishing.Homogeneous

inductive Page where
  | xBen | aBen | xZ | aZ
  deriving DecidableEq, Repr
open Page

/-- Discount for a Sacha tweet in the pool, before removing thread
duplicates. Inputs in the witness have no ties within the author. -/
def adjusted (u v w : Rat) : Rat :=
  if v > u then (if w > u then 7/16 else 5/8) * u
  else (if w > u then 5/8 else 1) * u

def published (y z : Rat) : Page :=
  if 45 ≤ adjusted 56 y z then
    if 100 ≤ adjusted z 56 y then xZ else xBen
  else
    if 100 ≤ adjusted z 56 y then aZ else aBen

def two (x y : Rat) := max x y + (5/8) * min x y

/-- Weight the largest, middle and smallest of Sacha's three tweets. -/
def three (x y z : Rat) : Rat :=
  let hi := max x (max y z)
  let lo := min x (min y z)
  hi + (5/8) * (x+y+z-hi-lo) + (7/16) * lo

def value (y z : Rat) : Page → Rat
  | xBen => 100 + two 56 y
  | aBen => 100 + 45 + y
  | xZ => three 56 y z
  | aZ => 45 + two y z

def best (y z : Rat) : Page → Rat
  | xBen => max 56 y
  | aBen => y
  | xZ => max 56 (max y z)
  | aZ => max y z

theorem sample :
    adjusted 56 24 20 = 56 ∧ adjusted 24 56 20 = 15 ∧ adjusted 20 56 24 = 35/4 ∧
    adjusted 56 48 64 = 35 ∧ adjusted 48 56 64 = 21 ∧ adjusted 64 56 48 = 64 ∧
    published 24 20 = xBen ∧ published 48 64 = aBen ∧
    value 24 20 xBen = 171 ∧ value 24 20 aBen = 169 ∧
    value 24 20 xZ = 319/4 ∧ value 24 20 aZ = 163/2 ∧
    value 48 64 xBen = 186 ∧ value 48 64 aBen = 193 ∧
    value 48 64 xZ = 120 ∧ value 48 64 aZ = 139 ∧
    best 24 20 xBen = 56 ∧ best 48 64 aBen = 48 := by
  decide +kernel

theorem forced (p : Page) :
    (value 24 20 (published 24 20) ≤ value 24 20 p → p = xBen) ∧
    (value 48 64 (published 48 64) ≤ value 48 64 p → p = aBen) := by
  cases p <;> decide +kernel

abbrev Rule := Rat → Rat → Page

/-- Protecting even just the best displayed score, even if a single
tweet is allowed to improve at a time, is already incompatible with
matching the published utility on these two inputs. The intermediate
page can be any of the four feasible outcomes. -/
theorem impossible (f : Rule)
    (protectY : ∀ y t z : Rat, 0 ≤ y → y ≤ t → 0 ≤ z →
      best y z (f y z) ≤ best t z (f t z))
    (protectZ : ∀ y z t : Rat, 0 ≤ y → 0 ≤ z → z ≤ t →
      best y z (f y z) ≤ best y t (f y t)) :
    ¬ (value 24 20 (published 24 20) ≤ value 24 20 (f 24 20) ∧
       value 48 64 (published 48 64) ≤ value 48 64 (f 48 64)) := by
  rintro ⟨old,new⟩
  have cmp := Rat.le_trans
    (protectY 24 48 20 (by decide) (by decide) (by decide))
    (protectZ 48 20 64 (by decide) (by decide) (by decide))
  rw [(forced _).1 old,(forced _).2 new] at cmp
  exact (by decide : ¬ best 24 20 xBen ≤ best 48 64 aBen) cmp

end Diminishing.Homogeneous
