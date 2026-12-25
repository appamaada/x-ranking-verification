import Proof.BestPair

/-!
A greatest safe improvement of the original selector on this fixed graph.
Here "improvement" is a constraint on *every* nonnegative score profile.
-/
namespace ThreadChoice.Pointwise
open Monotone

def NN (s : Score) := ∀ i ∈ batch.eligible, 0 ≤ s i

def NoLoss (f : Policy) := ∀ s, NN s → totalScore s (select batch s) ≤ totalScore s (f s)

/-- This relaxes the full requirements. Even these two properties, on the
nonnegative domain alone, suffice for the optimality argument below. -/
def Protected (f : Policy) :=
  (∀ s, NN s → f s ∈ tier batch) ∧
  ∀ s t, NN s → NN t → ∀ i ∈ f s, ∀ a, batch.author i = a →
    (∀ j, s j ≤ t j) → (∀ j, batch.author j ≠ a → t j = s j) →
    ∃ j ∈ f t, batch.author j = a ∧ s i ≤ t j

theorem protected_of_safe {f : Policy} (hf : Safe f) : Protected f := by
  refine ⟨fun s _ => in_tier (hf.1 s).1 (safe_coverage hf s),?_⟩
  intro s t _ _ i hi a ha inc fixed'
  obtain ⟨_,_,j,hj,aj,_,up⟩ := hf.2 s t a inc fixed' (List.mem_map.mpr ⟨i,hi,ha⟩)
  exact ⟨j,hj,aj,up i hi ha⟩

/-- x is the highest-priority tweet, z the other tweet of the same
author. The two possible assignments are xy and zw. -/
private structure Layout (x y z w : Nat) : Prop where
  xy : [x,y] ∈ tier batch
  pages : ∀ p ∈ tier batch, p = [x,y] ∨ p = [y,x] ∨ p = [z,w] ∨ p = [w,z]
  dist : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w
  auth : batch.author x = batch.author z ∧ batch.author y = batch.author w ∧
    batch.author x ≠ batch.author y
  pool : x ∈ batch.eligible ∧ y ∈ batch.eligible ∧ z ∈ batch.eligible ∧ w ∈ batch.eligible

variable {x y z w : Nat} {s : Score} {f : Policy}

private theorem tc_sum (L : Layout x y z w) (hi : ahead s x z) (hj : ahead s x w) :
    totalScore s (select batch s) = s x + s y := by
  have cmp := reps_opt batch s [x,y] L.xy
  have r := L.pages _ (reps_tier batch s)
  have size : (reps batch s).length = 2 := by grind
  have eq : select batch s = reps batch s := by
    rw [select,extra,size,show batch.limit = 2 from rfl]
    simp
  rw [eq]
  rcases r with e | e | e | e
  · simp [e,totalScore]; grind
  · simp [e,totalScore]; grind
  all_goals
    rw [e] at cmp
    have := cmp x (by simp) (by obtain ⟨_,a,b,_⟩ := L.dist; simp [a,b])
    simp [ahead] at this
    unfold ahead at hi hj
    grind

private theorem fixed_when_ahead (L : Layout x y z w) (pf : Protected f) (nl : NoLoss f)
    (nn : NN s) (hi : ahead s x z) (hj : ahead s x w) (win : s z + s w < s x + s y) :
    f s = [x,y] ∨ f s = [y,x] := by
  have bound := nl s nn
  rw [tc_sum L hi hj] at bound
  rcases L.pages _ (pf.1 s nn) with e | e | e | e
  · exact .inl e
  · exact .inr e
  all_goals simp [e,totalScore] at bound; grind

/-- When the lead author has a strict personal maximum, every safe
improvement of Thread Choice must keep that tweet. -/
private theorem force_top (L : Layout x y z w) (pf : Protected f) (nl : NoLoss f)
    (nn : NN s) (top : s z < s x) (early : ahead s x w) :
    totalScore s (f s) = s x + s y := by
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := L.dist
  obtain ⟨ax,ay,ne⟩ := L.auth
  have ny := nn y L.pool.2.1
  have nz := nn z L.pool.2.2.1
  have sw : s w ≤ s x := by unfold ahead at early; grind
  let t : Score := fun i => if i = z then 0 else s i
  have ht : NN t := by intro i hi; unfold t; have := nn i hi; grind
  have tx : t x = s x := by simp [t,xz]
  have ty : t y = s y := by simp [t,yz]
  have tz : t z = 0 := by simp [t]
  have tw : t w = s w := by simp [t,Ne.symm zw]
  have first : ahead t x z := Or.inl (by grind)
  have priorw : ahead t x w := by simpa only [ahead,tx,tw] using early
  have old : f t = [x,y] ∨ f t = [y,x] := by
    by_cases gap : t z + t w < t x + t y
    · exact fixed_when_ahead L pf nl ht first priorw gap
    -- At a tie, a tiny raise to the other author's low tweet breaks it.
    -- If they held the high tweet at t they could never accept this cut.
    let u : Score := fun i => if i = y then s x / 2 else t i
    have half : 0 < s x / 2 ∧ s x / 2 < s x := by grind
    have hu : NN u := by intro i hi; unfold u; have := ht i hi; grind
    have ux : u x = t x := by simp [u,xy]
    have uz : u z = t z := by simp [u,Ne.symm yz]
    have uw : u w = t w := by simp [u,Ne.symm yw]
    have uy : u y = s x / 2 := by simp [u]
    have pick := fixed_when_ahead L pf nl hu (by unfold ahead at *; grind)
      (by unfold ahead at *; grind) (by grind)
    apply Classical.byContradiction
    intro no
    have mem : w ∈ f t := by have := L.pages _ (pf.1 t ht); grind
    obtain ⟨j,hj,aj,up⟩ := pf.2 t u ht hu w mem _ ay.symm
      (by intro j; unfold u; grind)
      (by intro j hj; unfold u; grind)
    grind
  have mem : x ∈ f t := by grind
  obtain ⟨j,hj,aj,up⟩ := pf.2 t s ht nn x mem _ ax
    (by intro j; unfold t; grind)
    (by intro j hj; unfold t; grind)
  rcases L.pages _ (pf.1 s nn) with e | e | e | e
  · simp [e,totalScore]; grind
  · simp [e,totalScore]; grind
  all_goals simp [e] at hj; grind

private theorem layout0 : Layout 0 3 1 2 := by
  constructor <;> try rw [four_pages]
  all_goals decide +kernel

private theorem layout1 : Layout 1 2 0 3 := by
  constructor <;> try rw [four_pages]
  all_goals decide +kernel

private theorem layout3 : Layout 3 0 2 1 := by
  constructor <;> try rw [four_pages]
  all_goals decide +kernel

private theorem layout2 : Layout 2 1 3 0 := by
  constructor <;> try rw [four_pages]
  all_goals decide +kernel

/-- Without sacrificing a point relative to the original on any
nonnegative input, no protected policy can beat bestPair anywhere. -/
theorem bestPair_greatest (pf : Protected f) (nl : NoLoss f) (nn : NN s) :
    totalScore s (f s) ≤ totalScore s (bestPair s) := by
  have pages := pf.1 s nn
  rw [four_pages] at pages
  simp at pages
  rw [bestPair]
  split <;> split
  · by_cases st : s 1 < s 0
    · have h := force_top layout0 pf nl nn st (by unfold ahead; grind)
      simp [totalScore] at h ⊢
      grind
    · rcases pages with e | e | e | e <;> simp [e,totalScore] <;> grind
  · by_cases st : s 0 < s 1
    · have h := force_top layout1 pf nl nn st (by unfold ahead; grind)
      simp [totalScore] at h ⊢
      grind
    · rcases pages with e | e | e | e <;> simp [e,totalScore] <;> grind
  · by_cases st : s 2 < s 3
    · have h := force_top layout3 pf nl nn st (by unfold ahead; grind)
      simp [totalScore] at h ⊢
      grind
    · rcases pages with e | e | e | e <;> simp [e,totalScore] <;> grind
  · by_cases st : s 3 < s 2
    · have h := force_top layout2 pf nl nn st (by unfold ahead; grind)
      simp [totalScore] at h ⊢
      grind
    · rcases pages with e | e | e | e <;> simp [e,totalScore] <;> grind

/-- This greatest element is attainable and satisfies the original guarantees. -/
theorem best_safe_upgrade :
    Safe bestPair ∧ NoLoss bestPair ∧
      ∀ g, Protected g → NoLoss g → ∀ t, NN t → totalScore t (g t) ≤ totalScore t (bestPair t) :=
  ⟨bestPair_safe,fun t _ => bestPair_dominates t,fun _ h n _ m => bestPair_greatest h n m⟩

end ThreadChoice.Pointwise
