import Std

/-!
The obstruction holds for every rational repeat multiplier d and reply
multiplier w strictly between zero and one. Scores here are standalone.
Thread 1 has Sacha's original 1, Ada's reply a and Dan's reply z.
Thread 2 has Dan's original b and Sacha's reply y. Every reply with
standalone score r has raw score r/w. Only y and z change.
-/
namespace RelativeGeneral

structure Input where
  y : Rat
  z : Rat

inductive Page where
  | sd | ss | ad | as_ | dd | ds
  deriving DecidableEq, Repr
open Page

abbrev Rule := Input → Page

/-- All values except d and w are standalone tweet scores. -/
structure Family where
  d : Rat
  w : Rat
  a : Rat
  b : Rat
  y₀ : Rat
  y : Rat
  y₂ : Rat
  z₀ : Rat
  z : Rat

def family (d w : Rat) : Family :=
  let m := max d w
  let b := (1+m)/2
  ⟨d,w,(3+b)/4,b,w/2,(m+b)/2,(1+b)/2,w*b/2,(1+w)*b/2⟩

namespace Family
def P (r : Family) : Input := ⟨r.y₀,r.z⟩
def Q (r : Family) : Input := ⟨r.y,r.z₀⟩
def M (r : Family) : Input := ⟨r.y,r.z⟩
def T (r : Family) : Input := ⟨r.y₂,r.z⟩

structure Good (r : Family) : Prop where
  dpos : 0 < r.d
  dlt : r.d < 1
  wpos : 0 < r.w
  wlt : r.w < 1
  bpos : 0 < r.b
  blt : r.b < 1
  ba : r.b < r.a
  alt : r.a < 1
  y₀pos : 0 < r.y₀
  y₀w : r.y₀ < r.w
  wy : r.w < r.y
  dy : r.d < r.y
  yb : r.y < r.b
  by₂ : r.b < r.y₂
  y₂lt : r.y₂ < 1
  z₀pos : 0 < r.z₀
  z₀wb : r.z₀ < r.w*r.b
  wbz : r.w*r.b < r.z
  zb : r.z < r.b
  qaz : 1 + r.d < r.a + r.b
  tay : 1 + r.b < r.a + r.y₂

theorem construct {d w : Rat} (hd : 0 < d) (hd' : d < 1) (hw : 0 < w) (hw' : w < 1) :
    Good (family d w) := by
  let m := max d w
  let b := (1+m)/2
  have hm : d ≤ m ∧ w ≤ m ∧ m < 1 := by unfold m; rw [Rat.max_def]; split <;> grind
  have hb : 0 < b := by unfold b; grind
  have wb := Rat.mul_pos hw hb
  have wb' := Rat.mul_lt_mul_of_pos_right hw' hb
  change Good ⟨d,w,(3+b)/4,b,w/2,(m+b)/2,(1+b)/2,w*b/2,(1+w)*b/2⟩
  have eq : 2*b = 1+m := by unfold b; grind
  constructor <;> dsimp only <;> grind

/-- Comparing w times the original against a standalone reply is exactly
the raw score comparison whenever w is positive. -/
theorem raw_order {w : Rat} (orig reply : Rat) (hw : 0 < w) :
    w*orig < reply ↔ orig < reply/w := by
  rw [Rat.lt_div_iff hw, Rat.mul_comm]

/-- First score = original. Second score = reply. -/
def poolScores (r : Family) (orig reply : Rat) : Rat × Rat :=
  if r.w*orig < reply then (r.d*orig,reply) else (orig,r.d*reply)

def published (r : Family) (i : Input) : Page :=
  let (x,y) := r.poolScores 1 i.y
  let (b,z) := r.poolScores r.b i.z
  if x ≥ r.a ∧ x ≥ z then (if b ≥ y then sd else ss)
  else if r.a ≥ z then (if b ≥ y then ad else as_)
  else (if b ≥ y then dd else ds)

def pair (r : Family) (u v : Rat) := max u v + r.d * min u v

def value (r : Family) (i : Input) : Page → Rat
  | sd => 1 + r.b
  | ss => r.pair 1 i.y
  | ad => r.a + r.b
  | as_ => r.a + i.y
  | dd => r.pair r.b i.z
  | ds => i.z + i.y

def sacha : Page → Bool
  | sd | ss | as_ | ds => true
  | _ => false

def dan : Page → Bool
  | sd | ad | dd | ds => true
  | _ => false

def best (i : Input) : Page → Rat
  | sd => 1
  | ss => max 1 i.y
  | as_ | ds => i.y
  | _ => 0

def drop (f : Rule) (i j : Input) := max 0 (best i (f i) - best j (f j))

def Dominates (r : Family) (f : Rule) : Prop :=
  ∀ i, 0 ≤ i.y → 0 ≤ i.z → r.value i (r.published i) ≤ r.value i (f i)

def Visibility (f : Rule) : Prop :=
  (∀ y t z : Rat, 0 ≤ y → y < t → 0 ≤ z →
    sacha (f ⟨y,z⟩) → sacha (f ⟨t,z⟩)) ∧
  (∀ y z t : Rat, 0 ≤ y → 0 ≤ z → z < t →
    dan (f ⟨y,z⟩) → dan (f ⟨y,t⟩))

/-- Require the drop comparison only for Sacha and only when he appears
on all four relevant pages. This weaker requirement already fails. -/
def RelativeDrop (r : Family) (f : Rule) : Prop :=
  ∀ y t z : Rat, 0 ≤ y → y < t → 0 ≤ z →
    sacha (r.published ⟨y,z⟩) → sacha (r.published ⟨t,z⟩) →
    sacha (f ⟨y,z⟩) → sacha (f ⟨t,z⟩) →
    drop f ⟨y,z⟩ ⟨t,z⟩ ≤ drop r.published ⟨y,z⟩ ⟨t,z⟩

variable {r : Family}

theorem baseline (g : r.Good) :
    r.published r.P = sd ∧ r.published r.Q = ad ∧
    r.published r.M = as_ ∧ r.published r.T = as_ := by
  have db := Rat.mul_lt_mul_of_pos_left g.blt g.dpos
  have yb := Rat.mul_lt_mul_of_pos_left (show r.y₀ < r.b by cases g; grind) g.dpos
  have dz := Rat.mul_lt_mul_of_pos_right g.dlt g.z₀pos
  cases g
  simp only [published, P, Q, M, T, poolScores, Rat.mul_one]
  refine ⟨?_,?_,?_,?_⟩ <;> grind

theorem pair_bound (g : r.Good) {u v : Rat} (hu : u ≤ 1) (hv : v ≤ 1) :
    r.pair u v ≤ 1 + r.d := by
  have u' := Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt g.dpos)
  have v' := Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt g.dpos)
  unfold pair
  rw [Rat.max_def, Rat.min_def]
  split <;> grind

theorem six (g : r.Good) (p : Page) :
    (r.value r.P sd ≤ r.value r.P p → p = sd) ∧
    (r.value r.Q ad ≤ r.value r.Q p → dan p) ∧
    (r.value r.M as_ ≤ r.value r.M p → sacha p → dan p → p = sd) ∧
    (r.value r.T as_ ≤ r.value r.T p → p = as_) := by
  have h₀ := pair_bound g (u := 1) (v := r.y₀) (by decide) (by cases g; grind)
  have h₁ := pair_bound g (u := 1) (v := r.y) (by decide) (by cases g; grind)
  have h₂ := pair_bound g (u := 1) (v := r.y₂) (by decide) (Rat.le_of_lt g.y₂lt)
  have hz := pair_bound g (u := r.b) (v := r.z) (Rat.le_of_lt g.blt) (by cases g; grind)
  cases g
  cases p <;> simp only [value, P, Q, M, T, sacha, dan] <;> grind

theorem forced (g : r.Good) {f : Rule} (dom : r.Dominates f) (vis : Visibility f) :
    f r.M = sd ∧ f r.T = as_ := by
  have hy : 0 ≤ r.y ∧ r.y₀ < r.y ∧ r.y < r.y₂ := by cases g; grind
  have hz : 0 ≤ r.z ∧ r.z₀ < r.z := by cases g; grind
  have p := dom r.P (Rat.le_of_lt g.y₀pos) hz.1
  have q := dom r.Q hy.1 (Rat.le_of_lt g.z₀pos)
  have m := dom r.M hy.1 hz.1
  have t := dom r.T (show 0 ≤ r.y₂ by grind) hz.1
  obtain ⟨bp,bq,bm,bt⟩ := baseline g
  rw [bp] at p
  rw [bq] at q
  rw [bm] at m
  rw [bt] at t
  have old := (six g _).1 p
  have sa := vis.1 _ _ _ (Rat.le_of_lt g.y₀pos) hy.2.1 hz.1
    (show sacha (f r.P) by rw [old]; rfl)
  have da := vis.2 _ _ _ hy.1 (Rat.le_of_lt g.z₀pos) hz.2 ((six g _).2.1 q)
  exact ⟨(six g _).2.2.1 m sa da, (six g _).2.2.2 t⟩

theorem contradiction (g : r.Good) (f : Rule) (dom : r.Dominates f) (vis : Visibility f) :
    ¬ r.RelativeDrop f := by
  intro rel
  obtain ⟨m,t⟩ := forced g dom vis
  obtain ⟨_,_,bm,bt⟩ := baseline g
  have hy : 0 ≤ r.y ∧ r.y < r.y₂ ∧ r.y₂ < 1 ∧ 0 ≤ r.z := by cases g; grind
  have h := rel r.y r.y₂ r.z hy.1 hy.2.1 hy.2.2.2
    (show sacha (r.published r.M) by rw [bm]; rfl)
    (show sacha (r.published r.T) by rw [bt]; rfl)
    (show sacha (f r.M) by rw [m]; rfl)
    (show sacha (f r.T) by rw [t]; rfl)
  change drop f r.M r.T ≤ drop r.published r.M r.T at h
  unfold drop at h
  rw [m,t,bm,bt] at h
  simp only [best, M, T, Rat.max_def] at h
  grind

end Family

/-- A positive, fixed five-tweet layout exists for every genuine pair
of discounts, ruling out pointwise dominance with the two protections.
This does not require either rank protection or a score for absent authors. -/
theorem impossible {d w : Rat} (hd : 0 < d) (hd' : d < 1)
    (hw : 0 < w) (hw' : w < 1) :
    ∃ r : Family, r.d = d ∧ r.w = w ∧ r.Good ∧
      ∀ f : Rule, r.Dominates f → Family.Visibility f → ¬ r.RelativeDrop f :=
  ⟨family d w,rfl,rfl,Family.construct hd hd' hw hw',
    Family.contradiction (Family.construct hd hd' hw hw')⟩

end RelativeGeneral

#print axioms RelativeGeneral.Family.construct
#print axioms RelativeGeneral.Family.raw_order
#print axioms RelativeGeneral.Family.baseline
#print axioms RelativeGeneral.Family.six
#print axioms RelativeGeneral.Family.forced
#print axioms RelativeGeneral.impossible
