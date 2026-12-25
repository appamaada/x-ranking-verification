import Std

/-!
A local swap on a returned page. All tweet data are arbitrary. Authors are natural
numbers. There is no bound on the prefix, suffix, or number of authors.

     prefix B₁ B₂ A₂ suffix    becomes    prefix B₁ A₂ B₂ suffix

A has appeared in the prefix, A and B are different, and the suffix is empty or
starts with someone other than B. For the concentration guarantee, require that
A has appeared at most as many times as B just before the swapped positions.
-/
namespace Spacing

/-- Count equal-author edges, starting with the edge from the preceding author. -/
def edges : Option Nat → List Nat → Nat
  | _, [] => 0
  | prev, x :: xs => (if prev = some x then 1 else 0) + edges (some x) xs

/-- First zero-based occurrence. An absent author gets the page length. -/
def first (i : Nat) (xs : List Nat) := xs.findIdx (· == i)

/-- HHI numerator. Each unordered equal-author pair contributes twice and each
tweet contributes once, giving the sum of squared author counts. The denominator
is the square of the prefix length, identical for both orders. -/
def mass : List Nat → Nat
  | [] => 0
  | x :: xs => 1 + 2 * xs.count x + mass xs

theorem mass_perm {xs ys : List Nat} (h : xs.Perm ys) : mass xs = mass ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [mass, h.count_eq, ih]
  | swap x y zs =>
    by_cases h : x = y
    · subst y; rfl
    · simp only [mass, List.count_cons_of_ne h, List.count_cons_of_ne (Ne.symm h)]
      omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem mass_snoc (p : List Nat) (x : Nat) :
    mass (p ++ [x]) = 1 + 2 * p.count x + mass p := by
  rw [mass_perm (List.perm_append_comm (l₁ := p) (l₂ := [x]))]
  rfl

theorem fewer (p s : List Nat) (a b : Nat)
    (distinct : a ≠ b) (safe : s.head? ≠ some b) (prev : Option Nat) :
    edges prev (p ++ b :: a :: b :: s) < edges prev (p ++ b :: b :: a :: s) := by
  induction p generalizing prev with
  | cons x p ih =>
    simp only [List.cons_append, edges]
    exact Nat.add_lt_add_left (ih (some x)) _
  | nil =>
    cases s with
    | nil => simp [edges, distinct, Ne.symm distinct]
    | cons c s =>
      have cb : c ≠ b := by simpa using safe
      simp only [List.nil_append, edges, Option.some.injEq, Ne.symm cb,
        distinct, Ne.symm distinct, ↓reduceIte]
      omega

theorem first_unchanged (p s : List Nat) (a b i : Nat) (seen : a ∈ p) :
    first i (p ++ b :: a :: b :: s) = first i (p ++ b :: b :: a :: s) := by
  unfold first
  rw [List.findIdx_append, List.findIdx_append]
  by_cases ia : i = a
  · subst i
    have e : p.findIdx (· == a) < p.length :=
      List.findIdx_lt_length.mpr ⟨a, seen, by simp⟩
    simp only [e, ↓reduceIte]
  · by_cases ib : i = b
    · subst i; simp [List.findIdx_cons]
    · simp [List.findIdx_cons, Ne.symm ia, Ne.symm ib]

/-- Comparison of the maximum multiplicity via every upper bound. -/
def maxLE (new old : List Nat) : Prop :=
  ∀ bound : Nat, (∀ i, old.count i ≤ bound) → ∀ i, new.count i ≤ bound

def concentrationLE (new old : List Nat) : Prop :=
  mass new ≤ mass old ∧ maxLE new old

theorem concentration_perm {xs ys : List Nat} (h : xs.Perm ys) :
    concentrationLE xs ys := by
  refine ⟨Nat.le_of_eq (mass_perm h), ?_⟩
  intro bound hbound i
  rw [h.count_eq i]
  exact hbound i

theorem concentration_step (q : List Nat) (a b : Nat)
    (balanced : q.count a ≤ q.count b) :
    concentrationLE (q ++ [a]) (q ++ [b]) := by
  constructor
  · rw [mass_snoc, mass_snoc]; omega
  · intro bound hbound i
    by_cases h : a = i
    · subst i
      have hb := hbound b
      simp [List.count_append] at hb ⊢
      omega
    · have hi := hbound i
      simp only [List.count_append, List.count_singleton] at hi ⊢
      simp only [beq_iff_eq, h, ↓reduceIte]
      omega

theorem every_prefix (q s : List Nat) (a b : Nat)
    (balanced : q.count a ≤ q.count b) (k : Nat) :
    concentrationLE ((q ++ a :: b :: s).take k) ((q ++ b :: a :: s).take k) := by
  by_cases h : k ≤ q.length
  · rw [List.take_append_of_le_length h, List.take_append_of_le_length h]
    exact concentration_perm (.refl _)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
    subst k
    rw [List.take_length_add_append, List.take_length_add_append]
    match j with
    | 0 => exact concentration_perm (.refl _)
    | 1 => exact concentration_step q a b balanced
    | j + 2 => exact concentration_perm ((List.Perm.swap b a (s.take j)).append_left q)

variable {Tweet : Type} (author : Tweet → Nat)

/-- The whole sublist of an author's tweets is identical, including its order. -/
theorem sublist_same (p s : List Tweet) (x y z : Tweet) (i : Nat)
    (distinct : author z ≠ author y) :
    (p ++ x :: z :: y :: s).filter (fun t => author t == i) =
    (p ++ x :: y :: z :: s).filter (fun t => author t == i) := by
  by_cases h : author z = i
  · subst i
    simp [List.filter_cons, Ne.symm distinct]
  · simp [List.filter_cons, h]

structure Improvement (new old : List Tweet) : Prop where
  sameTweets : new.Perm old
  sameSublist : ∀ i, new.filter (fun t => author t == i) = old.filter (fun t => author t == i)
  sameFirst : ∀ i, first i (new.map author) = first i (old.map author)
  fewerRepeats : edges none (new.map author) < edges none (old.map author)
  everyPrefix : ∀ k, concentrationLE ((new.take k).map author) ((old.take k).map author)

theorem repair (p s : List Tweet) (x y z : Tweet)
    (repeatB : author x = author y) (distinct : author z ≠ author y)
    (seen : author z ∈ p.map author)
    (safe : (s.map author).head? ≠ some (author y))
    (balanced : (p.map author).count (author z) ≤ (p.map author).count (author y) + 1) :
    Improvement author (p ++ x :: z :: y :: s) (p ++ x :: y :: z :: s) := by
  constructor
  · exact ((List.Perm.swap y z s).cons x).append_left p
  · exact fun i => sublist_same author p s x y z i distinct
  · intro i
    simp only [List.map_append, List.map_cons, repeatB]
    exact first_unchanged _ _ _ _ _ seen
  · simp only [List.map_append, List.map_cons, repeatB]
    exact fewer _ _ _ _ distinct safe _
  · intro k
    simp only [List.map_take, List.map_append, List.map_cons, repeatB]
    have h : (p.map author ++ [author y]).count (author z) ≤
             (p.map author ++ [author y]).count (author y) := by
      simpa [List.count_append, Ne.symm distinct] using balanced
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      every_prefix (p.map author ++ [author y]) (s.map author) (author z) (author y) h k

/-- Strict improvements compose. Each step removes at least one edge. -/
theorem chain {xs ys zs : List Tweet} (p : Improvement author xs ys)
    (q : Improvement author ys zs) : Improvement author xs zs := by
  refine ⟨p.sameTweets.trans q.sameTweets, fun i => (p.sameSublist i).trans (q.sameSublist i),
    fun i => (p.sameFirst i).trans (q.sameFirst i),
    Nat.lt_trans p.fewerRepeats q.fewerRepeats, ?_⟩
  intro k
  obtain ⟨hm, hx⟩ := p.everyPrefix k
  obtain ⟨hm', hx'⟩ := q.everyPrefix k
  exact ⟨Nat.le_trans hm hm', fun n hn => hx n (hx' n hn)⟩

/-- Optional position-sensitive reader objective. Costs of moving a lower-scored
tweet earlier are visible to this objective even when the tweet set is unchanged.
The first position has weight w 0. -/
def weighted (w : Nat → Rat) (score : Tweet → Rat) : Nat → List Tweet → Rat
  | _, [] => 0
  | i, x :: xs => w i * score x + weighted w score (i+1) xs

/-- Exact change when z moves one place earlier and y one place later. -/
theorem weighted_change (p s : List Tweet) (y z : Tweet)
    (w : Nat → Rat) (score : Tweet → Rat) (i : Nat) :
    weighted w score i (p ++ z :: y :: s) - weighted w score i (p ++ y :: z :: s)
      = (w (i+p.length) - w (i+p.length+1)) * (score z - score y) := by
  induction p generalizing i with
  | nil => simp only [List.nil_append, weighted, List.length_nil, Nat.add_zero]; grind
  | cons x p ih =>
    simp only [List.cons_append, weighted, List.length_cons]
    have h := ih (i+1)
    rw [show i + (p.length + 1) = i+1+p.length by omega]
    grind

/-- An optional additional guard guarantees no loss under *every* nonincreasing
rational position-weight schedule for fixed individual tweet scores. -/
theorem weighted_guard (p s : List Tweet) (x y z : Tweet)
    (w : Nat → Rat) (score : Tweet → Rat)
    (decreasing : ∀ i, w (i+1) ≤ w i) (stronger : score y ≤ score z) :
    weighted w score 0 (p ++ x :: y :: z :: s) ≤ weighted w score 0 (p ++ x :: z :: y :: s) := by
  have h := weighted_change (p ++ [x]) s y z w score 0
  have hn : 0 ≤ (w (0+(p ++ [x]).length) - w (0+(p ++ [x]).length + 1)) * (score z - score y) := by
    exact Rat.mul_nonneg (by have := decreasing (0+(p ++ [x]).length); grind) (by grind)
  rw [← h] at hn
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hn
  grind

#print axioms mass_perm
#print axioms fewer
#print axioms first_unchanged
#print axioms every_prefix
#print axioms sublist_same
#print axioms repair
#print axioms chain
#print axioms weighted_change
#print axioms weighted_guard

end Spacing
