import Std

/-!
The entire 105-post search reduces to five destinations. Indices start at 1.
An author is identified by the original position of that author's first post.
The functions below map original post indices to their destinations. Their
values outside the feed carry no meaning.
-/
namespace Reduction

def slots : List Nat := [36, 46, 79, 83, 89]

def author (i : Nat) : Nat :=
  if i = 36 then 34 else if i = 46 then 1 else if i = 79 then 35
  else if i = 83 then 1 else if i = 89 then 26 else i

def InFeed (i : Nat) : Prop := 1 ≤ i ∧ i ≤ 105

def First (i : Nat) : Prop :=
  ∀ j, InFeed j → author j = author i → i ≤ j

/-- A bijection of the entire feed, with every first post fixed and the
relative order of posts by each author preserved. -/
structure Admissible (f : Nat → Nat) : Prop where
  bounds : ∀ i, InFeed i → InFeed (f i)
  inj : ∀ i j, InFeed i → InFeed j → f i = f j → i = j
  onto : ∀ j, InFeed j → ∃ i, InFeed i ∧ f i = j
  first : ∀ i, InFeed i → First i → f i = i
  order : ∀ i j, InFeed i → InFeed j → i < j → author i = author j → f i < f j

def project (f : Nat → Nat) : List Nat := [f 36, f 46, f 79, f 83, f 89]

def expand (a b c d e i : Nat) : Nat :=
  if i = 36 then a else if i = 46 then b else if i = 79 then c
  else if i = 83 then d else if i = 89 then e else i

@[simp] theorem project_expand (a b c d e : Nat) :
    project (expand a b c d e) = [a,b,c,d,e] := by rfl

theorem slot_bounds {i : Nat} (hi : i ∈ slots) : 36 ≤ i ∧ i ≤ 89 := by
  simp [slots] at hi
  omega

theorem slot_inFeed {i : Nat} (hi : i ∈ slots) : InFeed i := by
  have := slot_bounds hi
  unfold InFeed
  omega

theorem first_iff {i : Nat} : First i ↔ i ∉ slots := by
  constructor
  · intro h m
    simp [slots] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬36 ≤ 34) (h 34 (by unfold InFeed; decide) rfl)
    · exact (by decide : ¬46 ≤ 1) (h 1 (by unfold InFeed; decide) rfl)
    · exact (by decide : ¬79 ≤ 35) (h 35 (by unfold InFeed; decide) rfl)
    · exact (by decide : ¬83 ≤ 1) (h 1 (by unfold InFeed; decide) rfl)
    · exact (by decide : ¬89 ≤ 26) (h 26 (by unfold InFeed; decide) rfl)
  · intro h j _ same
    have e : author i = i := by simp [slots] at h; simp [author, h]
    have le : author j ≤ j := by unfold author; grind
    exact e ▸ same ▸ le

theorem fixed {f : Nat → Nat} (h : Admissible f) {i : Nat}
    (h₁ : 1 ≤ i) (h₂ : i ≤ 105) (h₃ : i ∉ slots) : f i = i :=
  h.first i ⟨h₁, h₂⟩ (first_iff.mpr h₃)

/-- Every feasible full-feed reranking occurs in the five-slot search. -/
theorem reduce {f : Nat → Nat} (h : Admissible f) :
    (project f).Perm slots ∧ f 46 < f 83 := by
  refine ⟨?_, h.order 46 83 (by unfold InFeed; decide) (by unfold InFeed; decide) (by decide) rfl⟩
  have nodup : slots.Nodup := by decide
  change (slots.map f).Perm slots
  have nd : (slots.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nodup)
    exact fun hi hj ne eq => ne (h.inj _ _ (slot_inFeed hi) (slot_inFeed hj) eq)
  apply (List.perm_ext_iff_of_nodup nd nodup).mpr
  intro j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have bi := slot_inFeed hi
    have bf := h.bounds _ bi
    apply Decidable.byContradiction
    intro hf
    exact hf ((h.inj i (f i) bi bf (fixed h bf.1 bf.2 hf).symm) ▸ hi)
  · intro hj
    obtain ⟨i, bi, rfl⟩ := h.onto j (slot_inFeed hj)
    refine List.mem_map.mpr ⟨i, ?_, rfl⟩
    apply Decidable.byContradiction
    intro hi
    rw [fixed h bi.1 bi.2 hi] at hj
    exact hi hj

theorem expand_fixed {a b c d e i : Nat} (h : i ∉ slots) : expand a b c d e i = i := by
  simp [slots] at h
  simp [expand, h]

theorem slot_image {f : Nat → Nat} (p : (project f).Perm slots)
    {i : Nat} (hi : i ∈ slots) : f i ∈ slots :=
  p.subset (show f i ∈ slots.map f from List.mem_map.mpr ⟨i, hi, rfl⟩)

theorem inj_slots {f : Nat → Nat} (p : (project f).Perm slots)
    {i j : Nat} (hi : i ∈ slots) (hj : j ∈ slots) (e : f i = f j) : i = j := by
  have nd := p.nodup_iff.mpr (by decide : slots.Nodup)
  simp [project, List.nodup_cons] at nd
  simp [slots] at hi hj
  grind

theorem order_cases {i j : Nat} (lt : i < j) (same : author i = author j) :
    (i = 46 ∧ j = 83) ∨ (i ≤ 35 ∧ j ∈ slots) := by
  unfold author at same
  simp [slots]
  split at same <;> split at same <;> grind

/-- Conversely, every five-slot permutation in the correct within-author
order gives a feasible full-feed reranking. -/
theorem lift {a b c d e : Nat} (p : [a,b,c,d,e].Perm slots) (o : b < d) :
    Admissible (expand a b c d e) := by
  have pp : (project (expand a b c d e)).Perm slots := p
  constructor
  · intro i bi
    by_cases hi : i ∈ slots
    · exact slot_inFeed (slot_image pp hi)
    · rwa [expand_fixed hi]
  · intro i j _ _ eq
    by_cases hi : i ∈ slots <;> by_cases hj : j ∈ slots
    · exact inj_slots pp hi hj eq
    · rw [expand_fixed hj] at eq
      exact False.elim (hj (eq ▸ slot_image pp hi))
    · rw [expand_fixed hi] at eq
      exact False.elim (hi (eq.symm ▸ slot_image pp hj))
    · rwa [expand_fixed hi, expand_fixed hj] at eq
  · intro j bj
    by_cases hj : j ∈ slots
    · have h : j ∈ slots.map (expand a b c d e) := pp.mem_iff.mpr hj
      obtain ⟨i, hi, eq⟩ := List.mem_map.mp h
      exact ⟨i, slot_inFeed hi, eq⟩
    · exact ⟨j, bj, expand_fixed hj⟩
  · intro i _ hi
    exact expand_fixed (first_iff.mp hi)
  · intro i j _ _ lt same
    rcases order_cases lt same with ⟨rfl, rfl⟩ | ⟨hi, hj⟩
    · exact o
    · have ni : i ∉ slots := fun m => (by have := slot_bounds m; omega)
      rw [expand_fixed ni]
      have := slot_bounds (slot_image pp hj)
      omega

/-- The five destinations recover every position of the original map. -/
theorem roundtrip {f : Nat → Nat} (h : Admissible f) {i : Nat} (hi : InFeed i) :
    expand (f 36) (f 46) (f 79) (f 83) (f 89) i = f i := by
  by_cases m : i ∈ slots
  · simp [slots] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [expand_fixed m, fixed h hi.1 hi.2 m]

/-- Absolute positional displacement measured in ranks. -/
def delta (i j : Nat) : Nat := (i - j) + (j - i)

def maxMove (a b c d e : Nat) : Nat :=
  max (delta 36 a) (max (delta 46 b) (max (delta 79 c) (max (delta 83 d) (delta 89 e))))

/-- Enforcing the maximum on the five variables is equivalent to checking
all 105 individual post displacements. -/
theorem cap_iff {f : Nat → Nat} (h : Admissible f) {d : Nat} :
    (∀ i, InFeed i → delta i (f i) ≤ d) ↔
    maxMove (f 36) (f 46) (f 79) (f 83) (f 89) ≤ d := by
  simp only [maxMove, Nat.max_le]
  constructor
  · intro all
    exact ⟨all 36 (by unfold InFeed; decide), all 46 (by unfold InFeed; decide),
      all 79 (by unfold InFeed; decide), all 83 (by unfold InFeed; decide),
      all 89 (by unfold InFeed; decide)⟩
  · rintro ⟨ha,hb,hc,hd,he⟩ i hi
    by_cases m : i ∈ slots
    · simp [slots] at m
      rcases m with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [fixed h hi.1 hi.2 m]
      simp [delta]

end Reduction
