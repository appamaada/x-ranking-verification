import Std

/-!
Two full places, one tweet per thread. Five fixed candidates.
Thread 1 has Sacha's original 56, Ada's reply (raw 72), Dan's reply z.
Thread 2 has Dan's original 47 and Sacha's reply y.
The only varying inputs are the two RAW reply scores. All authors are followed.
All candidates reach the conversation filter. Page identifies a selected set,
so this impossibility allows any display order. Nothing relies on absence
being a score of zero. The relative-drop test applies only when both rules
show the improving author on BOTH inputs.
-/
namespace Relative

structure Input where
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

def P : Input := ⟨32,48⟩
def Q : Input := ⟨60,40⟩
def M : Input := ⟨60,48⟩
def T : Input := ⟨68,48⟩

inductive Author where
  | sacha | ada | dan
  deriving DecidableEq, Repr
open Author

/-- First letter = winner in thread 1, second letter = winner in thread 2.
In each thread there is only one candidate per author. -/
inductive Page where
  | sd | ss | ad | as_ | dd | ds
  deriving DecidableEq, Repr
open Page

abbrev Rule := Input → Page

def reply (raw : Rat) := raw * (3/4)
def repeatFactor : Rat := 5/8

/-- For an author with an original and a reply, assign slots in raw-score
order. Then charge the individual reply multiplier. Ties favor originals. -/
def poolScores (original rawReply : Rat) : Rat × Rat :=
  if rawReply ≤ original then (original, reply rawReply * repeatFactor)
  else (original * repeatFactor, reply rawReply)

/-- Pool scores in the order Sacha, Ada, Dan in thread 1 and Dan,
Sacha in thread 2. Ada has a single tweet. -/
def scores (i : Input) : Rat × Rat × Rat × Rat × Rat :=
  let s := poolScores 56 i.y
  let d := poolScores 47 i.z
  (s.1, reply 72, d.2, d.1, s.2)

/-- Select each thread's largest adjusted score. Both winners fit.
All comparisons that determine the four example pages are strict. -/
def published (i : Input) : Page :=
  let (x,a,z,b,y) := scores i
  if x ≥ a ∧ x ≥ z then (if b ≥ y then sd else ss)
  else if a ≥ z then (if b ≥ y then ad else as_)
  else (if b ≥ y then dd else ds)

def sameAuthor (u v : Rat) : Rat :=
  max u v + repeatFactor * min u v

/-- Apply the author discounts afresh to the selected tweets. -/
def value (i : Input) : Page → Rat
  | sd => 56 + 47
  | ss => sameAuthor 56 (reply i.y)
  | ad => reply 72 + 47
  | as_ => reply 72 + reply i.y
  | dd => sameAuthor 47 (reply i.z)
  | ds => reply i.z + reply i.y

def present : Author → Page → Bool
  | sacha, sd | sacha, ss | sacha, as_ | sacha, ds => true
  | dan, sd | dan, ad | dan, dd | dan, ds => true
  | ada, ad | ada, as_ => true
  | _, _ => false

/-- The fallback is immaterial because the comparison requires presence. -/
def best (i : Input) : Author → Page → Rat
  | sacha, sd => 56
  | sacha, ss => max 56 (reply i.y)
  | sacha, as_ | sacha, ds => reply i.y
  | dan, sd | dan, ad => 47
  | dan, dd => max 47 (reply i.z)
  | dan, ds => reply i.z
  | ada, ad | ada, as_ => reply 72
  | _, _ => 0

def drop (f : Rule) (a : Author) (i j : Input) : Rat :=
  max 0 (best i a (f i) - best j a (f j))

def valid (i : Input) := 0 ≤ i.y ∧ 0 ≤ i.z

def raises (a : Author) (i j : Input) : Prop :=
  valid i ∧ valid j ∧
  match a with
  | sacha => i.y < j.y ∧ i.z = j.z
  | dan => i.z < j.z ∧ i.y = j.y
  | ada => False

def Visibility (f : Rule) : Prop :=
  ∀ a i j, raises a i j → present a (f i) → present a (f j)

def RelativeDrop (f : Rule) : Prop :=
  ∀ a i j, raises a i j →
    present a (published i) → present a (published j) →
    present a (f i) → present a (f j) →
    drop f a i j ≤ drop published a i j

def Dominates (f : Rule) : Prop :=
  ∀ i, valid i → value i (published i) ≤ value i (f i)

def WithinFour (f : Rule) (e : Rat) : Prop :=
  ∀ i ∈ [P,Q,M,T], value i (published i) ≤ value i (f i) + e

theorem baseline :
    scores P = (56,54,36,235/8,15) ∧
    scores Q = (35,54,75/4,47,45) ∧
    scores M = (35,54,36,235/8,45) ∧
    scores T = (35,54,36,235/8,51) ∧
    published P = sd ∧ published Q = ad ∧ published M = as_ ∧ published T = as_ ∧
    value P (published P) = 103 ∧ value Q (published Q) = 101 ∧
    value M (published M) = 99 ∧ value T (published T) = 105 ∧
    best M sacha (published M) = 45 ∧ best T sacha (published T) = 51 ∧
    drop published sacha M T = 0 := by decide +kernel

/-- Exhaust all six feasible pages. Even a deficit strictly below two
points on every input forces the selections used in the contradiction. -/
theorem six (p : Page) :
    (value P (published P) < value P p + 2 → p = sd) ∧
    (value Q (published Q) < value Q p + 2 → present dan p) ∧
    (value M (published M) < value M p + 2 → present sacha p → present dan p → p = sd) ∧
    (value T (published T) < value T p + 2 → p = as_) := by
  cases p <;> decide +kernel

theorem forced {f : Rule} {e : Rat} (h : WithinFour f e) (small : e < 2)
    (vis : Visibility f) : f M = sd ∧ f T = as_ := by
  have tight : ∀ i ∈ [P,Q,M,T], value i (published i) < value i (f i) + 2 := by
    intro i hi
    have := h i hi
    grind
  have p := (six (f P)).1 (tight P (by simp))
  have q := (six (f Q)).2.1 (tight Q (by simp))
  have sa := vis sacha P M (by unfold raises valid; decide +kernel) (by rw [p]; rfl)
  have da := vis dan Q M (by unfold raises valid; decide +kernel) q
  exact ⟨(six (f M)).2.2.1 (tight M (by simp)) sa da,
    (six (f T)).2.2.2 (tight T (by simp))⟩

theorem zero_gap {f : Rule} (dom : Dominates f) : WithinFour f 0 := by
  intro i hi
  rw [Rat.add_zero]
  apply dom
  simp at hi
  rcases hi with rfl | rfl | rfl | rfl <;> unfold valid <;> decide +kernel

/-- Matching X in value and guaranteeing visibility forces a five-point
loss while the same author's best displayed score on X gains six points. -/
theorem five_point_drop {f : Rule} (dom : Dominates f) (vis : Visibility f) :
    present sacha (f M) ∧ present sacha (f T) ∧
    present sacha (published M) ∧ present sacha (published T) ∧
    best M sacha (f M) = 56 ∧ best T sacha (f T) = 51 ∧
    best M sacha (published M) = 45 ∧ best T sacha (published T) = 51 ∧
    drop f sacha M T = 5 ∧ drop published sacha M T = 0 := by
  obtain ⟨m,t⟩ := forced (zero_gap dom) (by decide) vis
  unfold drop
  rw [m,t]
  decide +kernel

theorem lower_bound {f : Rule} {e : Rat} (h : WithinFour f e)
    (vis : Visibility f) (rel : RelativeDrop f) : 2 ≤ e := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨m,t⟩ := forced h (by grind) vis
  have test := rel sacha M T (by unfold raises valid; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by rw [m]; rfl) (by rw [t]; rfl)
  unfold drop at test
  rw [m,t] at test
  exact (by decide +kernel : ¬ (max (0:Rat) (best M sacha sd - best T sacha as_) ≤
    max 0 (best M sacha (published M) - best T sacha (published T)))) test

theorem impossible (f : Rule) (dom : Dominates f) (vis : Visibility f) :
    ¬ RelativeDrop f := fun rel =>
  (by decide : ¬ (2:Rat) ≤ 0) (lower_bound (zero_gap dom) vis rel)

/-- Exact additive cost on the four inputs only. Always take both
originals. This policy has no utility guarantee outside those inputs. -/
theorem sharp_four (e : Rat) :
    (∃ f, WithinFour f e ∧ Visibility f ∧ RelativeDrop f) ↔ 2 ≤ e := by
  constructor
  · rintro ⟨f,h,v,r⟩
    exact lower_bound h v r
  · intro ge
    refine ⟨fun _ => sd, ?_, ?_, ?_⟩
    · intro i hi
      have bound : value i (published i) ≤ value i sd + 2 := by
        simp at hi
        rcases hi with rfl | rfl | rfl | rfl <;> decide +kernel
      grind
    · intro _ _ _ _ h
      exact h
    · intro a i j _ _ _ _ _
      have eq : best i a sd = best j a sd := by cases a <;> rfl
      unfold drop
      rw [eq, Rat.sub_self]
      simp only [Rat.max_def]
      split <;> split <;> grind

end Relative

#print axioms Relative.baseline
#print axioms Relative.six
#print axioms Relative.forced
#print axioms Relative.five_point_drop
#print axioms Relative.lower_bound
#print axioms Relative.impossible
#print axioms Relative.sharp_four
