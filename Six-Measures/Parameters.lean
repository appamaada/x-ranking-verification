import Std

/-!
Seven candidates suffice independently of the precise penalties. Every
candidate is eligible. The first, second and third raw scores of one
author receive factors 1, d and e respectively, before replies receive
a further factor w. Only the highest resulting score per thread survives.

Thread I has A's original (5), B's reply (3), C's reply (4).
Thread II has A's original (a), C's reply (z).
Thread III has B's original (x), B's reply (1).
The numbers in parentheses are raw. B's reply to A and C's reply to A
in thread I both lose, yet consume those authors' first slots.
-/
namespace SevenTweets

structure Scores where
  a : Rat
  x : Rat
  z : Rat

def family (w d e : Rat) : Scores :=
  let s := (1-w)*(d-e)/4
  ⟨w*(1+2*s), w*(1+3*s), 1+s⟩

/-- Sufficient inequalities for the construction. -/
structure Bounds (w d e : Rat) (r : Scores) : Prop where
  wpos : 0 < w
  wlt : w < 1
  dpos : 0 < d
  dle : d ≤ 1
  ele : 0 ≤ e
  zpos : 1 < r.z
  zlt : r.z < 4
  wc : w < w*r.z
  ca : w*r.z < r.a
  ax : r.a < r.x
  xlt : r.x < 1
  slot : e*r.x < d*w

theorem construct {w d e : Rat} (hw : 0 < w) (hw' : w < 1)
    (he : 0 ≤ e) (hed : e < d) (hd : d ≤ 1) :
    Bounds w d e (family w d e) := by
  let s := (1-w)*(d-e)/4
  have p := Rat.mul_pos (show 0 < 1-w by grind) (show 0 < d-e by grind)
  have h₁ := Rat.mul_le_mul_of_nonneg_left (show d-e ≤ 1 by grind) (show 0 ≤ 1-w by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_right (show 1-w ≤ 1 by grind) (show 0 ≤ d-e by grind)
  have hs : 0 < s ∧ 3*s < 1-w ∧ 3*s < d-e := by unfold s; grind
  have w₁ := Rat.mul_lt_mul_of_pos_left (show (1:Rat) < 1+s by grind) hw
  have w₂ := Rat.mul_lt_mul_of_pos_left (show 1+s < 1+2*s by grind) hw
  have w₃ := Rat.mul_lt_mul_of_pos_left (show 1+2*s < 1+3*s by grind) hw
  have xlt : w*(1+3*s) < 1 := by
    have q := Rat.mul_lt_mul_of_pos_right hw' (show 0 < 3*s by grind)
    rw [Rat.mul_add, Rat.mul_one]
    grind
  have elt : e*(1+3*s) < d := by
    have q := Rat.mul_lt_mul_of_pos_right (show e < 1 by grind) (show 0 < 3*s by grind)
    rw [Rat.mul_add, Rat.mul_one]
    grind
  have slot := Rat.mul_lt_mul_of_pos_right elt hw
  rw [Rat.mul_assoc, Rat.mul_comm (1+3*s) w] at slot
  change Bounds w d e ⟨w*(1+2*s), w*(1+3*s), 1+s⟩
  constructor <;> (try dsimp only) <;> grind

/-- The strict raw orders determine slot assignments unambiguously.
A's two originals rank 5,a. B ranks 3,1,x. C ranks 4,z. -/
structure RawOrder (r : Scores) : Prop where
  authorA : 5 > r.a ∧ r.a > 0
  authorB : (3:Rat) > 1 ∧ 1 > r.x ∧ r.x > 0
  authorC : 4 > r.z ∧ r.z > 0

/-- B's reply on its own thread has adjusted score d*w.
C's reply on the second thread has adjusted score d*(w*z).
The other candidates use the raw slots fixed in RawOrder. -/
structure Winners (w d e : Rat) (r : Scores) : Prop where
  order : RawOrder r
  threadI : 5 > w*3 ∧ 5 > w*4
  threadII : d*r.a > d*(w*r.z)
  threadIII : d*w > e*r.x
  pageOrder : 5 > d*r.a ∧ d*r.a > d*w

theorem winners {w d e : Rat} {r : Scores} (b : Bounds w d e r) :
    Winners w d e r := by
  have cmp := Rat.mul_lt_mul_of_pos_left b.ca b.dpos
  have cmp' := Rat.mul_lt_mul_of_pos_left b.wc b.dpos
  have da := Rat.mul_le_mul_of_nonneg_right b.dle (show 0 ≤ r.a by cases b; grind)
  cases b
  constructor
  · constructor <;> grind
  all_goals grind

inductive Tweet where
  | a1 | a2 | bOrig | bSelf | bOther | cFirst | cSecond
  deriving DecidableEq
open Tweet

def author : Tweet → Nat
  | a1 | a2 => 1
  | bOrig | bSelf | bOther => 2
  | cFirst | cSecond => 3

def thread : Tweet → Nat
  | a1 | bOther | cFirst => 1
  | a2 | cSecond => 2
  | bOrig | bSelf => 3

def quality (w : Rat) (r : Scores) : Tweet → Rat
  | a1 => 5
  | a2 => r.a
  | bOrig => r.x
  | bSelf => w
  | bOther => w*3
  | cFirst => w*4
  | cSecond => w*r.z

def old : List Tweet := [a1,a2,bSelf]
def new : List Tweet := [a1,bOrig,cSecond]

def count (p : List Tweet) (i : Nat) := (p.map author).count i

def unique (p : List Tweet) := (p.map author).eraseDups.length

/-- At fixed length three this is nine times the HHI. -/
def concentration (p : List Tweet) := count p 1 ^ 2 + count p 2 ^ 2 + count p 3 ^ 2

def largest (p : List Tweet) := max (count p 1) (max (count p 2) (count p 3))

def repeats : List Tweet → Nat
  | x :: y :: xs => (if author x = author y then 1 else 0) + repeats (y :: xs)
  | _ => 0

/-- Zero-based first position. Absent gives page length. -/
def first (p : List Tweet) (i : Nat) := (p.map author).idxOf i

def best (w : Rat) (r : Scores) (p : List Tweet) (i : Nat) :=
  ((p.filter (fun t => author t == i)).map (quality w r)).foldl max 0

def total (w : Rat) (r : Scores) (p : List Tweet) := (p.map (quality w r)).sum

/-- Each author appears at most twice in these pages, and the strongest
occurs first. This specializes the displayed-page value to those pages. -/
def value (w d : Rat) (r : Scores) (p : List Tweet) :=
  let slots := fun (i : Nat) =>
    let q := ((p.filter (fun t => author t == i)).map (quality w r))
    match q with
    | [] => 0
    | [a] => a
    | a :: b :: _ => max a b + d * min a b
  slots 1 + slots 2 + slots 3

/-- Strictness in the two author-indexed dimensions is witnessed by
author B. No previously displayed author loses either guarantee. -/
structure Six (w d : Rat) (r : Scores) : Prop where
  sameThreads : (old.map thread).Perm (new.map thread)
  feasible : (new.map thread).Nodup
  relevance : total w r old < total w r new
  discounted : value w d r old < value w d r new
  represented : unique old < unique new
  hhi : concentration new < concentration old
  share : largest new < largest old
  spacing : repeats new < repeats old
  positions : ∀ i, first new i ≤ first old i
  earlier : first new 2 < first old 2
  qualities : ∀ i, best w r old i ≤ best w r new i
  better : best w r old 2 < best w r new 2
  pointwise : ∀ t ∈ old.zip new, quality w r t.1 ≤ quality w r t.2
  gains : quality w r a2 < quality w r bOrig ∧ quality w r bSelf < quality w r cSecond

theorem six {w d e : Rat} {r : Scores} (b : Bounds w d e r) : Six w d r := by
  have da := Rat.mul_le_mul_of_nonneg_right b.dle (show 0 ≤ r.a by cases b; grind)
  cases b
  constructor
  · decide
  · decide
  · simp [total, old, new, quality]; grind
  · simp [value, old, new, author, quality, Rat.max_def, Rat.min_def]; grind
  · decide
  · decide
  · decide
  · decide
  · intro i
    by_cases h : i = 1
    · subst i; decide
    by_cases h' : i = 2
    · subst i; decide
    by_cases h'' : i = 3
    · subst i; decide
    simp [first, old, new, author, List.idxOf, List.findIdx_cons, Ne.symm h, Ne.symm h', Ne.symm h'']
  · decide
  · intro i
    by_cases h : i = 1
    · subst i; simp [best, old, new, author, quality, Rat.max_def]; grind
    by_cases h' : i = 2
    · subst i; simp [best, old, new, author, quality, Rat.max_def]; grind
    by_cases h'' : i = 3
    · subst i; simp [best, old, new, author, quality, Rat.max_def]; grind
    simp [best, old, new, author, Ne.symm h, Ne.symm h', Ne.symm h'']
  · simp [best, old, new, author, quality, Rat.max_def]; grind
  · intro t ht; simp [old, new] at ht; rcases ht with h | h | h <;> subst t <;> simp [quality] <;> grind
  · simp [quality]; grind

/-- Weighting the three positions by any nonnegative attention profile
still gives a strict gain if either of the last two positions is read. -/
theorem weighted {w d : Rat} {r : Scores} (h : Six w d r)
    (u v t : Rat) (hv : 0 ≤ v) (ht : 0 ≤ t) (read : 0 < v ∨ 0 < t) :
    u*5 + v*r.a + t*w < u*5 + v*r.x + t*(w*r.z) := by
  obtain ⟨hb,hc⟩ := h.gains
  simp only [quality] at hb hc
  rcases read with q | q
  · have a := Rat.mul_lt_mul_of_pos_left hb q
    have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hc) ht
    grind
  · have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hb) hv
    have b := Rat.mul_lt_mul_of_pos_left hc q
    grind

/-- This gain cannot be interpreted as an increase in the sum of
candidate scores frozen after the pool-based discounts. Both chosen
alternatives strictly lost their respective thread comparisons. -/
theorem frozen {w d e : Rat} {r : Scores} (h : Winners w d e r) :
    5 + e*r.x + d*(w*r.z) < 5 + d*r.a + d*w := by
  have a := h.threadII
  have b := h.threadIII
  grind

/-- The same seven roles work for all such multipliers. Scores depend
on the parameters. This theorem concerns existence of strict improvements
on some inputs, with every affected standalone position improved. -/
theorem exists_strict {w d e : Rat} (hw : 0 < w) (hw' : w < 1)
    (he : 0 ≤ e) (hed : e < d) (hd : d ≤ 1) :
    ∃ r : Scores, Winners w d e r ∧ Six w d r :=
  let b := construct hw hw' he hed hd
  ⟨family w d e, winners b, six b⟩

end SevenTweets

#print axioms SevenTweets.construct
#print axioms SevenTweets.winners
#print axioms SevenTweets.six
#print axioms SevenTweets.weighted
#print axioms SevenTweets.frozen
#print axioms SevenTweets.exists_strict
