import Frontier

/-! Exact numerical frontier, summed directly over the sample's actual intervals. -/
namespace Rolling

def sumLT (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumLT f n + f n

theorem sumLT_le {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumLT f n ≤ sumLT g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumLT, sumLT]
    exact Nat.add_le_add (ih (fun i l => h i (by omega))) (h n (by omega))

def tally (f : Nat → Nat → Nat) :=
  sumLT (fun r => sumLT (fun i => f i (r+1)) (r+1)) 105

theorem tally_le {f g : Nat → Nat → Nat}
    (h : ∀ i j, i < j → j ≤ 105 → f i j ≤ g i j) : tally f ≤ tally g := by
  apply sumLT_le
  intro r hr
  apply sumLT_le
  exact fun i hi => h i (r+1) hi hr

/-- Count a window once when it has more distinct authors than the baseline.
    The unchanged singleton authors cancel on both sides. -/
def improved (p : Plan) := tally fun i j =>
  if (core original i j).distinct < (core p i j).distinct then 1 else 0

theorem improved_mono {p q : Plan} (h : Dominates p q) : improved q ≤ improved p := by
  apply tally_le
  intro i j hi hj
  have cmp := (h i j hi hj).1
  simp only [window, addSingles] at cmp
  split <;> split <;> omega

def unique35 (p : Plan) := sumLT (fun i =>
  if 35 ≤ (window p i (i+35)).distinct then 1 else 0) 71

theorem unique35_mono {p q : Plan} (h : Dominates p q) : unique35 q ≤ unique35 p := by
  apply sumLT_le
  intro i hi
  have cmp := (h i (i+35) (by omega) (by omega)).1
  split <;> split <;> omega

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem total : tally (fun _ _ => 1) = 5565 := by decide +kernel
theorem baseline_count : improved original = 0 := by decide +kernel
theorem small_count : improved small = 120 := by decide +kernel
theorem medium_count : improved medium = 656 := by decide +kernel
theorem large_count : improved large = 920 := by decide +kernel

theorem unique_counts :
    unique35 original = 38 ∧ unique35 small = 38 ∧
    unique35 medium = 48 ∧ unique35 large = 56 := by decide +kernel

def frontier (B : Nat) :=
  if B < 6 then 0 else if B < 10 then 120 else if B < 43 then 656 else 920

def frontier35 (B : Nat) :=
  if B < 10 then 38 else if B < 43 then 48 else 56

theorem attained (B : Nat) :
    improved (choice B) = frontier B ∧ unique35 (choice B) = frontier35 B := by
  obtain ⟨z,s,m,l⟩ := unique_counts
  unfold choice frontier frontier35
  split
  · simp only [show B < 10 by omega, ite_true]
    exact ⟨baseline_count,z⟩
  split
  · exact ⟨small_count,s⟩
  split
  · exact ⟨medium_count,m⟩
  · exact ⟨large_count,l⟩

theorem upper_bounds (B : Nat) {p : Plan} (hp : Legal p) (h : cost p ≤ B) :
    improved p ≤ frontier B ∧ unique35 p ≤ frontier35 B := by
  rw [← (attained B).1, ← (attained B).2]
  have dom := greatest B hp h
  exact ⟨improved_mono dom, unique35_mono dom⟩

/-- Exact inverse. A target above 920 is impossible at any cost. -/
def required (k : Nat) :=
  if k = 0 then 0 else if k ≤ 120 then 6 else if k ≤ 656 then 10 else 43

theorem inverse (k B : Nat) :
    (∃ p, Legal p ∧ cost p ≤ B ∧ k ≤ improved p) ↔
      k ≤ 920 ∧ required k ≤ B := by
  have num : k ≤ frontier B ↔ k ≤ 920 ∧ required k ≤ B := by
    unfold frontier required
    split <;> split <;> try omega
    all_goals repeat first | omega | split
  rw [← num]
  constructor
  · rintro ⟨p,h,c,hk⟩
    exact Nat.le_trans hk (upper_bounds B h c).1
  · intro h
    exact ⟨choice B, (feasible B).1, (feasible B).2, (attained B).1.symm ▸ h⟩

end Rolling
