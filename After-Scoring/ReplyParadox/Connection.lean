import ReplyParadox.Duels
import ReplyParadox.Repair

/-!
# Agreement of the two exact models

The duel calculation has a closed form. Here we recover both scores by
running the full per-author list algorithm, then looking them up by their
original indices. This checks both scoring policies, including stable ties.
-/
namespace ReplyParadox.Connection

open Duels

def embed (x : Duels.Post) : Repair.Post :=
  ⟨x.index, x.base, if x.isReply then 3/4 else 1⟩

def sortKey : Policy → Repair.Post → Rat
  | .published => Repair.Post.base
  | .repaired => Repair.Post.adjusted

@[simp] theorem embed_adjusted (x : Duels.Post) :
    (embed x).adjusted = individual x := by
  simp [embed, Repair.Post.adjusted, individual]
  split <;> simp_all

@[simp] theorem key_agrees (p : Policy) (x : Duels.Post) :
    sortKey p (embed x) = key p x := by
  cases p <;> simp [sortKey, embed_adjusted, key, show (embed x).base = x.base from rfl]

/-- Input is in increasing index order. Separate authors are scored separately. -/
def batch (p : Policy) (x y : Duels.Post) : List (Nat × Rat) :=
  let run := Repair.assign (sortKey p)
  let awards := if x.author = y.author then run [embed x, embed y]
                else run [embed x] ++ run [embed y]
  awards.map fun a => (a.post.id, a.score)

/-- Looking up either candidate in the batch yields its exact duel score. -/
theorem score_agreement (p : Policy) (x y : Duels.Post) (order : x.index < y.index) :
    (batch p x y).lookup x.index = some (scoreAgainst p x y) ∧
    (batch p x y).lookup y.index = some (scoreAgainst p y x) := by
  have ne := Nat.ne_of_lt order
  have xne := beq_eq_false_iff_ne.mpr ne
  have yne := beq_eq_false_iff_ne.mpr (Ne.symm ne)
  have id : ∀ t, (embed t).id = t.index := fun _ => rfl
  by_cases same : x.author = y.author
  · have xy : precedes p x y ↔ key p y ≤ key p x := by unfold precedes; grind
    have yx : precedes p y x ↔ ¬ key p y ≤ key p x := by unfold precedes; grind
    simp [batch, same, Repair.assign, Repair.ordered_pair, scoreAgainst, xy, yx]
    split <;> simp [List.zipIdx_cons, Repair.Award.score,
      Repair.factor_one, List.lookup_cons, id, xne, yne]
  · simp [batch, same, Ne.symm same, Repair.assign, Repair.ordered, scoreAgainst,
      List.zipIdx_cons, Repair.Award.score, id, List.lookup_cons, yne]

/-- Compare two distinct posts. Always restore input order before sorting. -/
def winsInBatch (p : Policy) (x y : Duels.Post) : Prop :=
  let scores := if x.index < y.index then batch p x y else batch p y x
  x.index ≠ y.index ∧ ∃ a b, scores.lookup x.index = some a ∧
    scores.lookup y.index = some b ∧ b < a

theorem wins_iff (p : Policy) (x y : Duels.Post) :
    winsInBatch p x y ↔ x.index ≠ y.index ∧ beats p x y := by
  rcases Nat.lt_trichotomy x.index y.index with h | h | h
  · obtain ⟨hx, hy⟩ := score_agreement p x y h
    simp [winsInBatch, h, hx, hy, beats]
  · simp [winsInBatch, h]
  · obtain ⟨hy, hx⟩ := score_agreement p y x h
    simp [winsInBatch, Nat.not_lt_of_ge (Nat.le_of_lt h), hx, hy, beats]

/-- The three-card strategy wins when the actual list scorer decides each duel. -/
theorem strategy_wins (first : Card) :
    winsInBatch .published (cardPost (respond first)) (cardPost first) := by
  rw [wins_iff]
  exact ⟨by cases first <;> decide, (always_wins first).2⟩

/-- Transferring the acyclicity result to the list scorer needs no assumptions
about how ties between distinct authors are broken, since wins are strict. -/
theorem no_repaired_cycles {ι : Type} (posts : ι → Duels.Post)
    (valid : ∀ i, 0 ≤ (posts i).base) (i : ι) :
    ¬ Relation.TransGen (fun k l => winsInBatch .repaired (posts k) (posts l)) i i := by
  intro path
  apply repaired_acyclic posts valid i
  suffices ∀ j, Relation.TransGen (fun k l => winsInBatch .repaired (posts k) (posts l)) i j →
      Relation.TransGen (fun k l => beats .repaired (posts k) (posts l)) i j from this i path
  intro j h
  induction h with
  | single h => exact .single ((wins_iff ..).mp h).2
  | tail _ h ih => exact .tail ih ((wins_iff ..).mp h).2

end ReplyParadox.Connection
