import Std

/-!
# Rock, Paper, Shitpost

Pairwise comparisons at the batch scoring stage. Every post comes from
a followed account. The inputs are base scores after any upstream adjustment.
They and the original candidate order stay fixed when the pair changes.
There are no class factors, boosts or later reranking. We use exact rationals.

A strict cycle means three *separate* two-post runs. It cannot describe the
order returned by one sort of a single batch.
-/

namespace ReplyParadox.Duels

structure Post where
  author : Nat
  index : Nat  -- input position, used for stable ties
  isReply : Bool
  base : Rat

inductive Policy where
  | published
  | repaired

/-- The score of a post without other posts by the same author. -/
def individual (x : Post) : Rat :=
  if x.isReply then x.base * (3/4) else x.base

/-- The only difference between the two policies is the sort key. -/
def key : Policy → Post → Rat
  | .published, x => x.base
  | .repaired, x => individual x

def precedes (p : Policy) (x y : Post) : Prop :=
  key p x > key p y ∨ (key p x = key p y ∧ x.index < y.index)

instance (p : Policy) (x y : Post) : Decidable (precedes p x y) := by
  unfold precedes
  infer_instance

/-- In a two-post pool, only the lower-ranked post of a shared author
receives the diversity multiplier 1/4 + (3/4)(1/2) = 5/8. -/
def scoreAgainst (p : Policy) (x y : Post) : Rat :=
  if x.author = y.author ∧ precedes p y x then individual x * (5/8)
  else individual x

def beats (p : Policy) (x y : Post) : Prop :=
  scoreAgainst p x y > scoreAgainst p y x

/-- A is a reply, B an original by the same author, C a different author's original.
Stable ties put A before B. -/
def A (a : Rat) : Post := ⟨0, 0, true, a⟩
def B (b : Rat) : Post := ⟨0, 1, false, b⟩
def C (c : Rat) : Post := ⟨1, 2, false, c⟩

def cycle (p : Policy) (a b c : Rat) : Prop :=
  beats p (A a) (B b) ∧ beats p (B b) (C c) ∧ beats p (C c) (A a)

/-- Exact region for the strict cycle A beats B, B beats C, C beats A.
The endpoint b = a is included because the reply wins stable ties in the
ordering used to assign the diversity discount. -/
theorem published_cycle_iff (a b c : Rat) (ha : 0 ≤ a) :
    cycle .published a b c ↔ b ≤ a ∧ a * (3/4) < c ∧ c < b := by
  simp [cycle, beats, scoreAgainst, precedes, key, individual, A, B, C]
  grind

/-- The reverse orientation never occurs in this configuration. -/
theorem no_reverse_cycle (a b c : Rat) (ha : 0 ≤ a) :
    ¬ (beats .published (B b) (A a) ∧ beats .published (C c) (B b) ∧
       beats .published (A a) (C c)) := by
  simp [beats, scoreAgainst, precedes, key, individual, A, B, C]
  grind

inductive Card where
  | reply
  | essay
  | rival

def cardPost : Card → Post
  | .reply => A 9
  | .essay => B 8
  | .rival => C 7

def respond : Card → Card
  | .reply => .rival
  | .essay => .reply
  | .rival => .essay

theorem always_wins (first : Card) :
    respond first ≠ first ∧
    beats .published (cardPost (respond first)) (cardPost first) := by
  have wins := (published_cycle_iff 9 8 7 (by grind)).mpr (by grind)
  unfold cycle at wins
  cases first <;> simp [respond, cardPost] <;> grind

private theorem nonnegative {x : Post} (h : 0 ≤ x.base) : 0 ≤ individual x := by
  unfold individual
  split <;> grind

/-- Each strict repaired win agrees with a single, pool-independent ordering.
An exact tie on individual scores can become a strict win through stable order. -/
theorem repaired_win_precedes {x y : Post} (hx : 0 ≤ x.base) (hy : 0 ≤ y.base)
    (win : beats .repaired x y) : precedes .repaired x y := by
  have nx := nonnegative hx
  have ny := nonnegative hy
  simp only [beats, scoreAgainst, precedes, key] at win ⊢
  grind

/-- Any nonempty chain of repaired wins moves strictly down the same ordering. -/
theorem repaired_chain {ι : Type} (posts : ι → Post)
    (valid : ∀ i, 0 ≤ (posts i).base) {i j : ι}
    (path : Relation.TransGen (fun k l => beats .repaired (posts k) (posts l)) i j) :
    precedes .repaired (posts i) (posts j) := by
  induction path with
  | single h => exact repaired_win_precedes (valid _) (valid _) h
  | tail _ h ih =>
    have step := repaired_win_precedes (valid _) (valid _) h
    unfold precedes at ih step ⊢
    grind

/-- No cycles of any positive length, for any family of nonnegative posts
with fixed input positions. Different-author ties need not be broken. -/
theorem repaired_acyclic {ι : Type} (posts : ι → Post)
    (valid : ∀ i, 0 ≤ (posts i).base) (i : ι) :
    ¬ Relation.TransGen (fun k l => beats .repaired (posts k) (posts l)) i i := by
  intro path
  have impossible := repaired_chain posts valid path
  unfold precedes at impossible
  grind

end ReplyParadox.Duels
