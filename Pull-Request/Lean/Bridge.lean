import PairProof
import ReplyParadox.Guarded

/-!
The actual Aeneas result is used below. Scores are represented as exact
integer multiples of the least positive binary64 value. We never replace a
rounded product by its real-arithmetic counterpart. The caller must pass the
old winner for that author, preserve input IDs, and leave other posts alone.
-/
open Aeneas.Std Aeneas.Std.Result
open ReplyParadox Repair TopK Guarded Binary64

namespace rounding

def scored (i : Nat) (x : U64) : Award := recorded i (units x.val)

theorem extracted_change {i j : Nat} {rest : List Award}
    (old low high proposed : U64) (keep : Bool)
    (leader : ∀ t ∈ scored j low :: rest, prior (scored i old) t) :
    ∃ a b, rescore_pair old low high proposed keep = ok (a, b) ∧
      Change (scored i old :: scored j low :: rest) (scored i a :: scored j b :: rest) := by
  obtain ⟨a, b, run, h⟩ := rescore_pair_spec old low high proposed keep
  refine ⟨a, b, run, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨pos, order, up, _, down, lt, cost, rfl, rfl⟩
  · exact Or.inl (.refl _)
  · have proof := (guarded_pair (down := down.val) keep pos order up lt cost leader).1
    cases keep <;> exact proof

/-- All eligible calls reach the proposed high score. -/
theorem reaches_high {i j : Nat} {rest : List Award}
    (old low high proposed : U64) (keep : Bool)
    (leader : ∀ t ∈ scored j low :: rest, prior (scored i old) t)
    (pos : 0 < low.val) (order : low.val ≤ old.val) (up : old.val < high.val)
    (finite : high.val < 0x7ff0000000000000) (valid : proposed.val < 0x7ff0000000000000) :
    ∃ a b, rescore_pair old low high proposed keep = ok (a, b) ∧
      best (scored i a :: scored j b :: rest) = (units high.val : Rat) := by
  obtain ⟨down, run, lt, cost, _⟩ := rescore_pair_valid old low high proposed keep
    pos order up finite valid
  refine ⟨_, _, run, ?_⟩
  have proof := (guarded_pair (down := down.val) keep pos order up lt cost leader).2
  cases keep <;> exact proof

/-- Either unchanged or the result of one call per author, in any storage order.
    The input indices for ties are part of the entries. -/
def Applied (xs ys : List Award) : Prop :=
  xs.Perm ys ∨
  ∃ (i j : Nat) (old low high proposed a b : U64) (keep : Bool) (rest : List Award),
    xs.Perm (scored i old :: scored j low :: rest) ∧
    ys.Perm (scored i a :: scored j b :: rest) ∧
    (∀ t ∈ scored j low :: rest, prior (scored i old) t) ∧
    rescore_pair old low high proposed keep = ok (a,b)

theorem Applied.change {xs ys : List Award} (h : Applied xs ys) : Change xs ys := by
  rcases h with same | ⟨i,j,o,l,h,p,a,b,k,r,hx,hy,lead,run⟩
  · exact Or.inl same
  obtain ⟨a',b',run',safe⟩ := extracted_change o l h p k lead
  rw [run] at run'
  rw [Aeneas.Std.Result.ok.injEq] at run'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj run'
  exact safe.perm hx hy

theorem extracted_ranking {old new : Rule} {ps : Feed}
    (runs : ∀ xs ∈ ps, Applied (old xs) (new xs))
    (ids : unique (pool old ps)) (k : Nat) :
    (∀ xs ∈ ps, best (old xs) ≤ best (new xs)) ∧
    distinct old ps k ≤ distinct new ps k ∧ Total.total old ps k ≤ Total.total new ps k :=
  ⟨fun xs hx => (runs xs hx).change.best_le,
   every_cutoff (fun xs hx => (runs xs hx).change) ids k⟩

/-- Condition on the wrapper for comparing two *different* inputs.
Either the published result already attains the largest standalone score
and is kept, or the caller passes that score to an eligible pair update.
The hash-map scan and the floating products supplying these bits are external. -/
def Targeted (high : U64) (xs ys : List Award) : Prop :=
  (xs.Perm ys ∧ best xs = (units high.val : Rat)) ∨
  ∃ (i j : Nat) (old low proposed a b : U64) (keep : Bool) (rest : List Award),
    xs.Perm (scored i old :: scored j low :: rest) ∧
    ys.Perm (scored i a :: scored j b :: rest) ∧
    (∀ t ∈ scored j low :: rest, prior (scored i old) t) ∧
    0 < low.val ∧ low.val ≤ old.val ∧ old.val < high.val ∧
    high.val < 0x7ff0000000000000 ∧ proposed.val < 0x7ff0000000000000 ∧
    rescore_pair old low high proposed keep = ok (a,b)

theorem Targeted.best_eq {h : U64} {xs ys : List Award} (run : Targeted h xs ys) :
    best ys = (units h.val : Rat) := by
  rcases run with ⟨perm,eq⟩ | ⟨i,j,o,l,p,a,b,k,r,_,hy,lead,pos,ord,up,hf,pf,call⟩
  · exact (Rat.le_antisymm (Change.best_le (Or.inl perm.symm))
      (Change.best_le (Or.inl perm))).trans eq
  obtain ⟨a',b',run',eq⟩ := reaches_high o l h p k lead pos ord up hf pf
  rw [call, Aeneas.Std.Result.ok.injEq] at run'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj run'
  exact (Rat.le_antisymm (Change.best_le (Or.inl hy))
    (Change.best_le (Or.inl hy.symm))).trans eq

/-- Different batches, increasing rounded standalone maximum. Unlike the
fixed-input comparison, this needs the eligibility/coverage hypothesis. -/
theorem extracted_upgrade {first second : U64} {xs ys us vs : List Award}
    (before : Targeted first xs ys) (later : Targeted second us vs)
    (improves : first.val ≤ second.val) : best ys ≤ best vs := by
  rw [before.best_eq, later.best_eq, Rat.natCast_le_natCast]
  exact units_le improves

end rounding
