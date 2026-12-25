import Optimizer

/-!
Reference solver for an arbitrary finite feed. The feed lists distinct post IDs
in original rank order. An external function gives each post's author ID.
Every nonempty contiguous window has one vote, regardless of its length.
Exhaustive enumeration is a specification, intended for small instances.
-/
namespace Arbitrary

/-- Zero-based start and positive length. -/
abbrev Window := Nat × Nat

def windows (n : Nat) : List Window :=
  (List.range n).flatMap fun i => (List.range (n - i)).map fun j => (i, j + 1)

theorem mem_windows {n i k : Nat} :
    (i, k) ∈ windows n ↔ 0 < k ∧ i + k ≤ n := by
  simp only [windows, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, j, hj, rfl, rfl⟩
    omega
  · rintro ⟨hk, h⟩
    exact ⟨i, by omega, k - 1, by omega, rfl, by omega⟩

/-- The window count does not give extra weight to any index pair. -/
theorem windows_nodup (n : Nat) : (windows n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro x y h e
    have := (Prod.mk.inj e).2
    omega
  · apply List.Pairwise.imp _ List.pairwise_lt_range
    intro i j h x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    intro e
    exact (Nat.ne_of_lt h) (Prod.mk.inj e).1

def slice (xs : List Nat) (w : Window) : List Nat := (xs.drop w.1).take w.2

/-- The number of authors, largest author count, and sum of squared counts.
    On an equal-length window, the latter two have the same ordering as
    maximum share and HHI since the denominators are fixed. -/
structure Profile where
  distinct : Nat
  peak : Nat
  squares : Nat

def profile (author : Nat → Nat) (xs : List Nat) (w : Window) : Profile :=
  let ids := (slice xs w).map author
  let counts := ids.eraseDups.map (fun a => ids.count a)
  ⟨counts.length, counts.foldr max 0, (counts.map fun c => c * c).sum⟩

def NoLoss (before after : Profile) : Prop :=
  before.distinct ≤ after.distinct ∧ after.peak ≤ before.peak ∧ after.squares ≤ before.squares

instance (before after : Profile) : Decidable (NoLoss before after) := by
  unfold NoLoss
  infer_instance

def postsBy (author : Nat → Nat) (xs : List Nat) (a : Nat) : List Nat :=
  xs.filter fun id => author id == a

/-- Preserve each author's first position and entire ordered list of posts. -/
def Protected (author : Nat → Nat) (xs ys : List Nat) (a : Nat) : Prop :=
  (ys.map author).idxOf a = (xs.map author).idxOf a ∧
  postsBy author ys a = postsBy author xs a

instance (author : Nat → Nat) (xs ys : List Nat) (a : Nat) :
    Decidable (Protected author xs ys a) := by
  unfold Protected
  infer_instance

def movement (xs ys : List Nat) (id : Nat) : Nat :=
  (xs.idxOf id - ys.idxOf id) + (ys.idxOf id - xs.idxOf id)

def displacement (xs ys : List Nat) : Nat := (xs.map (movement xs ys)).foldr max 0

private theorem max_le_all (f : Nat → Nat) (l : List Nat) (d : Nat) :
    (l.map f).foldr max 0 ≤ d ↔ ∀ x ∈ l, f x ≤ d := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.max_le, ih]

theorem displacement_le {xs ys : List Nat} {d : Nat} :
    displacement xs ys ≤ d ↔ ∀ id ∈ xs, movement xs ys id ≤ d :=
  max_le_all _ _ _

/-- Direct specification, independent of how the solver enumerates candidates. -/
structure Feasible (author : Nat → Nat) (xs : List Nat) (cap : Nat) (ys : List Nat) :
    Prop where
  samePosts : ys.Perm xs
  capped : ∀ id ∈ xs, movement xs ys id ≤ cap
  authors : ∀ a ∈ xs.map author, Protected author xs ys a
  windows : ∀ i k, 0 < k → i + k ≤ xs.length →
    NoLoss (profile author xs (i,k)) (profile author ys (i,k))

def safe (author : Nat → Nat) (xs ys : List Nat) : Bool :=
  ((xs.map author).eraseDups.all fun a => decide (Protected author xs ys a)) &&
  ((windows xs.length).all fun w => decide (NoLoss (profile author xs w) (profile author ys w)))

/-- The number of contiguous windows with strictly more distinct authors. -/
def gain (author : Nat → Nat) (xs ys : List Nat) : Nat :=
  (windows xs.length).countP fun w =>
    decide ((profile author xs w).distinct < (profile author ys w).distinct)

theorem feasible_iff {author : Nat → Nat} {xs ys : List Nat} {cap : Nat} :
    Feasible author xs cap ys ↔
    Optimizer.Feasible (safe author xs) (displacement xs) cap (Optimizer.perms xs) ys := by
  simp only [Optimizer.Feasible, Optimizer.mem_perms, safe, Bool.and_eq_true,
    List.all_eq_true, List.mem_eraseDups, decide_eq_true_eq, displacement_le]
  constructor
  · intro h
    refine ⟨h.samePosts, ⟨h.authors, ?_⟩, h.capped⟩
    rintro ⟨i, k⟩ hw
    exact h.windows i k (mem_windows.mp hw).1 (mem_windows.mp hw).2
  · rintro ⟨hp, ⟨ha, hw⟩, hc⟩
    exact ⟨hp, hc, ha, fun i k hk hi => hw (i,k) (mem_windows.mpr ⟨hk, hi⟩)⟩

theorem identity_feasible (author : Nat → Nat) (xs : List Nat) (cap : Nat) :
    Feasible author xs cap xs := by
  refine ⟨.rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  · intro id _
    simp [movement]
  · intro i k _ _
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

def solve (author : Nat → Nat) (feed : List Nat) (cap : Nat) : List Nat :=
  (Optimizer.best (safe author feed) (displacement feed) (gain author feed)
    cap (Optimizer.perms feed)).getD feed

/-- The fallback is unreachable. The formula includes empty feeds and zero caps. -/
theorem solve_optimal (author : Nat → Nat) (feed : List Nat) (cap : Nat) :
    Feasible author feed cap (solve author feed cap) ∧
    ∀ ys, Feasible author feed cap ys →
      gain author feed ys ≤ gain author feed (solve author feed cap) := by
  obtain ⟨y, hy⟩ := Optimizer.complete _ _ (gain author feed) _ _
    (feasible_iff.mp (identity_feasible author feed cap))
  obtain ⟨hf, hu⟩ := Optimizer.optimal _ _ _ _ _ hy
  have eq : solve author feed cap = y := by simp [solve, hy]
  rw [eq]
  exact ⟨feasible_iff.mpr hf, fun ys h => hu ys (feasible_iff.mp h)⟩

/-- The optimum for any looser cap is at least as large. -/
theorem gain_monotone (author : Nat → Nat) (feed : List Nat) {d e : Nat} (h : d ≤ e) :
    gain author feed (solve author feed d) ≤ gain author feed (solve author feed e) := by
  have hf := (solve_optimal author feed d).1
  apply (solve_optimal author feed e).2
  exact { hf with capped := fun id hi => Nat.le_trans (hf.capped id hi) h }

end Arbitrary
