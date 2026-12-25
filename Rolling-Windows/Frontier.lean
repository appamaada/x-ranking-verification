import Windows
import Optimizer
import Reduction

/-!
For every integer budget, show that one feasible ranking is best in all three
coordinates simultaneously on every window. The enumeration compares with
every permissible permutation, even a permutation that hurts other windows.
-/
namespace Rolling

def verifyBand (p : Plan) (upper : Nat) : Bool :=
  (Optimizer.perms original.list).all fun xs =>
    let q := decode xs
    if q.b < q.d ∧ cost q ≤ upper then gridCheck p q else true

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem band0 : verifyBand original 5 = true := by decide +kernel
theorem band6 : verifyBand small 9 = true := by decide +kernel
theorem band10 : verifyBand medium 42 = true := by decide +kernel
theorem band43 : verifyBand large 53 = true := by decide +kernel

theorem legal0 : Legal original := ⟨.rfl, by decide⟩
theorem legal6 : Legal small :=
  ⟨Optimizer.mem_perms.mp (by decide), by decide⟩
theorem legal10 : Legal medium :=
  ⟨Optimizer.mem_perms.mp (by decide), by decide⟩
theorem legal43 : Legal large :=
  ⟨Optimizer.mem_perms.mp (by decide), by decide⟩

theorem band_sound {p q : Plan} {u : Nat} (hp : Legal p) (hq : Legal q)
    (bound : cost q ≤ u) (check : verifyBand p u = true) : Dominates p q := by
  have mem := Optimizer.mem_perms.mpr hq.1
  have t := List.all_eq_true.mp check q.list mem
  simp only [decode_list, hq.2, bound, and_self, ite_true] at t
  exact grid_sound hp hq t

theorem max_cost {q : Plan} (h : Legal q) : cost q ≤ 53 := by
  have slot : ∀ x ∈ q.list, 36 ≤ x ∧ x ≤ 89 :=
    fun _ m => Reduction.slot_bounds (h.1.mem_iff.mp m)
  have := slot q.a (by simp [Plan.list])
  have := slot q.b (by simp [Plan.list])
  have := slot q.c (by simp [Plan.list])
  have := slot q.d (by simp [Plan.list])
  have := slot q.e (by simp [Plan.list])
  simp only [cost, distance, Nat.max_le]
  omega

theorem feasible (B : Nat) : Legal (choice B) ∧ cost (choice B) ≤ B := by
  unfold choice
  split
  · exact ⟨legal0, by change 0 ≤ B; omega⟩
  split
  · exact ⟨legal6, by change 6 ≤ B; omega⟩
  split
  · exact ⟨legal10, by change 10 ≤ B; omega⟩
  · exact ⟨legal43, by change 43 ≤ B; omega⟩

theorem greatest (B : Nat) {q : Plan} (hq : Legal q) (cap : cost q ≤ B) :
    Dominates (choice B) q := by
  unfold choice
  split
  · exact band_sound legal0 hq (by omega) band0
  split
  · exact band_sound legal6 hq (by omega) band6
  split
  · exact band_sound legal10 hq (by omega) band10
  · exact band_sound legal43 hq (max_cost hq) band43

theorem no_regression (B : Nat) : Dominates (choice B) original :=
  greatest B legal0 (Nat.zero_le B)

theorem monotone {B C : Nat} (le : B ≤ C) :
    Dominates (choice C) (choice B) :=
  greatest C (feasible B).1 (Nat.le_trans (feasible B).2 le)

/-- Any objective monotone in these pointwise comparisons gives the same
    chosen plan an optimal score. Its maximizer need not be unique. -/
theorem objective (score : Plan → Nat)
    (mono : ∀ p q, Legal p → Legal q → Dominates p q → score q ≤ score p)
    (B : Nat) {q : Plan} (hq : Legal q) (cap : cost q ≤ B) :
    score q ≤ score (choice B) :=
  mono _ _ (feasible B).1 hq (greatest B hq cap)

def compress (f : Nat → Nat) : Plan := ⟨f 36, f 46, f 79, f 83, f 89⟩
def ranking (p : Plan) := Reduction.expand p.a p.b p.c p.d p.e

def Allowed (f : Nat → Nat) (B : Nat) :=
  Reduction.Admissible f ∧ ∀ i, Reduction.InFeed i → Reduction.delta i (f i) ≤ B

theorem valid_full (B : Nat) : Allowed (ranking (choice B)) B := by
  obtain ⟨h,c⟩ := feasible B
  have a : Reduction.Admissible (ranking (choice B)) := Reduction.lift h.1 h.2
  exact ⟨a, (Reduction.cap_iff a).mpr c⟩

/-- Full search domain of 105-post permutations. -/
theorem full_frontier (B : Nat) :
    Allowed (ranking (choice B)) B ∧
    ∀ f, Allowed f B → Dominates (compress (ranking (choice B))) (compress f) := by
  refine ⟨valid_full B, ?_⟩
  rintro f ⟨a,c⟩
  exact greatest B (q := compress f) (Reduction.reduce a) ((Reduction.cap_iff a).mp c)

end Rolling
