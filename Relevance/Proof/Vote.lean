import Proof.Minimax

/-!
When the two full assignments always include exactly the same authors,
another policy is possible if we allow a fixed author order. This example
shows why a sorted-order impossibility argument needs its order hypothesis.
-/
namespace ThreadChoice.Cycle

/-- Each author gives their whole larger score to the corresponding side,
breaking personal ties toward false. -/
def ballot (s : Scores) (b : Bool) (i : Nat) : Nat :=
  if decide (s false i < s true i) = b then s b i else 0

def tally (k : Nat) (s : Scores) (b : Bool) :=
  ((List.range k).map (ballot s b)).sum

def vote (k : Nat) : Rule where
  pick s := decide (tally k s false < tally k s true)
  pos _ i := i

private theorem sum_le {xs : List Nat} (f g : Nat → Nat)
    (bounds : ∀ i ∈ xs, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (bounds i List.mem_cons_self)
      (ih fun j hj => bounds j (List.mem_cons_of_mem _ hj))

private theorem sum_both (xs : List Nat) (s : Scores) (b : Bool) :
    (xs.map (s b)).sum ≤
      (xs.map (ballot s false)).sum + (xs.map (ballot s true)).sum := by
  induction xs with
  | nil => simp
  | cons i l ih =>
    have : s b i ≤ ballot s false i + ballot s true i := by
      cases b <;> simp [ballot] <;> grind
    simp only [List.map_cons,List.sum_cons]
    omega

/-- At least half of *either* assignment's total, for any number of authors. -/
theorem vote_ratio (k : Nat) (s : Scores) (b : Bool) :
    total k s b ≤ 2 * total k s ((vote k).pick s) := by
  have cmp (c : Bool) : tally k s c ≤ total k s c :=
    sum_le _ _ (by intro i _; unfold ballot; grind)
  have both : total k s b ≤ tally k s false + tally k s true :=
    sum_both _ _ _
  have f := cmp false
  have t := cmp true
  by_cases lt : tally k s false < tally k s true
  · simp [vote,lt]; omega
  · simp [vote,lt]; omega

/-- A switch that would hurt the improver is impossible. Their old
ballot would have stayed on the same side and could only grow. -/
theorem vote_safe (k : Nat) : Protects k (vote k) := by
  intro s t i hi inc
  refine ⟨?_,Nat.le_refl _⟩
  apply Classical.byContradiction
  intro bad
  generalize old : (vote k).pick s = b at bad
  have diff : (vote k).pick t ≠ b := by
    intro e
    rw [e] at bad
    exact bad (inc.1 b i hi)
  have sw : (vote k).pick t = !b := by
    grind
  rw [sw] at bad
  have loss : t (!b) i < s b i := Nat.lt_of_not_ge bad
  have gain : tally k s b ≤ tally k t b ∧ tally k t (!b) ≤ tally k s (!b) := by
    have pay : ∀ j ∈ List.range k,
        ballot s b j ≤ ballot t b j ∧ ballot t (!b) j ≤ ballot s (!b) j := by
      intro j hj
      by_cases eq : j = i
      · subst j
        have lo := inc.1 (!b) i hi
        have high := inc.1 b i hi
        cases b <;> simp [ballot] at * <;> grind
      · have same := fun c => inc.2 c j (List.mem_range.mp hj) eq
        simp [ballot,same]
    exact ⟨sum_le _ _ (fun j hj => (pay j hj).1),sum_le _ _ (fun j hj => (pay j hj).2)⟩
  cases b <;> simp [vote] at sw gain old <;> omega


private def pair (H x : Nat) (b : Bool) : Scores := fun c i =>
  if i = c.toNat then H else if i = b.toNat then x else 0

private theorem pair_total {k : Nat} (hk : 2 ≤ k) (H x : Nat) (b : Bool) :
    total k (pair H x b) b = H ∧ total k (pair H x b) (!b) = H+x := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases sm : k = 1
    · subst k
      cases b <;> simp [total,pair,List.range_succ,Nat.add_comm]
    have prev := ih (by omega)
    have empty (c : Bool) : pair H x b c k = 0 := by
      cases b <;> cases c <;> simp [pair] <;> grind
    simp only [total,List.range_succ,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton,empty,Nat.add_zero]
    exact prev

/-- Two active authors force the one-half upper bound even on longer
cycles, for any order and without any assumption about tie handling. -/
theorem free_sharp {k : Nat} {r : Rule} (hk : 2 ≤ k) (prot : Protects k r)
    {p q : Nat} (_hq : 0 < q) (better : q < p*2) :
    ∃ s : Scores, q * total k s (r.pick s) < p * total k s (!(r.pick s)) := by
  let H := p+1
  let s := pair H 0 false
  let b := r.pick s
  let t := pair H p b
  have within : b.toNat < k := by cases b <;> simp <;> omega
  have inc : Raises k s t b.toNat := by
    unfold Raises t s pair
    constructor <;> intros <;> grind
  have stay : r.pick t = b := by
    have le : s b b.toNat ≤ t (r.pick t) b.toNat := (prot _ _ _ within inc).1
    have eq : ∀ c d : Bool, c.toNat = d.toNat ↔ c = d := by decide
    simp only [s,t,pair,eq,H,↓reduceIte] at le
    grind
  refine ⟨t,?_⟩
  rw [stay,(pair_total hk H p b).1,(pair_total hk H p b).2]
  have sep := Nat.mul_le_mul_right H (show q+1 ≤ p*2 by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm] at sep
  rw [Nat.mul_add]
  unfold H at *
  simp only [Nat.mul_add,Nat.mul_one] at *
  omega

end ThreadChoice.Cycle
