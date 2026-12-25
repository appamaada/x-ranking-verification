import Std
/-!
Guarded repair on an eligible shortlist, after exclusions and before conversation
deduplication. No limit on the number of tweets, authors, threads or page length.
The formal guarantee compares two pages on ONE input. It has no premise about
how the baseline was produced. Examples.lean executes a specific baseline.
-/
namespace Pareto

structure Tweet where
  id : Nat
  author : Nat
  thread : Nat
  raw : Rat
  reply : Bool
  deriving DecidableEq, Repr
abbrev Page := List Tweet

def standalone (t : Tweet) : Rat := max 0 t.raw * (if t.reply then 3/4 else 1)

def discount (n : Nat) : Rat := 1/4 + 3/4 * (1/2 : Rat)^n

/-- Rank within author, breaking ties on the score used for ranking by ID.
Users supply unique IDs. The sum of displayed contributions is invariant to
how ties in the standalone scores are resolved. -/
def adjusted (key : Tweet → Rat) (scope : Page) (t : Tweet) : Rat :=
  let n := (scope.filter fun u => u.author == t.author &&
    (key u > key t || (key u == key t && u.id < t.id))).length
  standalone t * discount n

def frozen (pool : Page) (t : Tweet) := adjusted Tweet.raw pool t
def total (p : Page) := (p.map standalone).sum
def utility (p : Page) := (p.map (adjusted standalone p)).sum
def authors (p : Page) := (p.map Tweet.author).eraseDups
def count (p : Page) (a : Nat) := (p.map Tweet.author).count a
/-- HHI numerator. Both pages must have the same length. -/
def mass (p : Page) := ((authors p).map fun a => (count p a)^2).sum
def peak (p : Page) := ((authors p).map (count p)).foldr max 0
def repeats (p : Page) :=
  ((p.zip p.tail).filter fun z => z.1.author == z.2.author).length
def first (p : Page) (a : Nat) := (p.map Tweet.author).idxOf a
def best (p : Page) (a : Nat) :=
  ((p.filter (·.author == a)).map standalone).foldr max 0

def feasible (pool : Page) (k : Nat) (p : Page) : Prop :=
  p.length = k ∧ (p.map Tweet.thread).Nodup ∧ ∀ t ∈ p, t ∈ pool
instance (pool : Page) (k : Nat) (p : Page) : Decidable (feasible pool k p) := by
  unfold feasible; infer_instance

/-- First and best are protected separately for EVERY previously visible author.
No fictitious gains from assigning zeros to absent authors. -/
def safe (x y : Page) : Prop :=
  y.length = x.length ∧
  total x ≤ total y ∧ utility x ≤ utility y ∧
  (authors x).length ≤ (authors y).length ∧
  mass y ≤ mass x ∧ peak y ≤ peak x ∧
  repeats y ≤ repeats x ∧
  (∀ a ∈ authors x, a ∈ authors y ∧ first y a ≤ first x a ∧ best x a ≤ best y a)
instance (x y : Page) : Decidable (safe x y) := by unfold safe; infer_instance

def gain (x y : Page) : Prop :=
  total x < total y ∨ utility x < utility y ∨
  (authors x).length < (authors y).length ∨
  mass y < mass x ∨ peak y < peak x ∨ repeats y < repeats x ∨
  (∃ a ∈ authors x, first y a < first x a ∨ best x a < best y a)
instance (x y : Page) : Decidable (gain x y) := by unfold gain; infer_instance

/-- Stronger than Pareto. The authors who improve first position and best
quality need not be the same, though Bob witnesses both in our examples. -/
def allSix (x y : Page) : Prop :=
  safe x y ∧ total x < total y ∧ utility x < utility y ∧
  (authors x).length < (authors y).length ∧
  mass y < mass x ∧ peak y < peak x ∧ repeats y < repeats x ∧
  (∃ a ∈ authors x, first y a < first x a) ∧ (∃ a ∈ authors x, best x a < best y a)
instance (x y : Page) : Decidable (allSix x y) := by unfold allSix; infer_instance

/-- Optional extra guard. Every position protects standalone relevance. Every
prefix protects both concentration metrics, author count and repeat count. -/
def protectedOrder (x y : Page) : Prop :=
  (∀ z ∈ x.zip y, standalone z.1 ≤ standalone z.2) ∧
  ∀ k ∈ List.range (x.length + 1),
    (authors (x.take k)).length ≤ (authors (y.take k)).length ∧
    mass (y.take k) ≤ mass (x.take k) ∧ peak (y.take k) ≤ peak (x.take k) ∧
    repeats (y.take k) ≤ repeats (x.take k)
instance (x y : Page) : Decidable (protectedOrder x y) := by unfold protectedOrder; infer_instance

/-- Every potential policy is subject to the same six tests. Additional checks
can restrict choices, e.g. require a strict gain in each group or frozen ties. -/
abbrev Check := Page → Page → Bool
def plain : Check := fun _ _ => true
def strong : Check := fun x y => decide (allSix x y ∧ protectedOrder x y)
def tied (pool : Page) : Check := fun x y =>
  strong x y && decide (x.map (frozen pool) = y.map (frozen pool))

def beats (extra : Check) (pool x y : Page) : Prop :=
  feasible pool x.length y ∧ safe x y ∧ gain x y ∧ extra x y = true
instance (extra : Check) (pool x y : Page) : Decidable (beats extra pool x y) := by
  unfold beats; infer_instance

def choose (extra : Check) (pool x : Page) (menu : List Page) : Page :=
  (menu.find? (fun y => decide (beats extra pool x y))).getD x

theorem safe_refl (x : Page) : safe x x := by simp [safe]
theorem gain_irrefl (x : Page) : ¬gain x x := by simp [gain]

/-- Every change is strictly Pareto improving. No input-size bound. -/
theorem sound (extra : Check) (pool x : Page) (menu : List Page) :
    choose extra pool x menu = x ∨ beats extra pool x (choose extra pool x menu) := by
  unfold choose
  cases h : menu.find? (fun y => decide (beats extra pool x y)) with
  | none => exact Or.inl rfl
  | some y =>
    have he := List.find?_some h
    exact Or.inr (of_decide_eq_true he)

theorem dominates (extra : Check) (pool x : Page) (menu : List Page)
    (hx : feasible pool x.length x) :
    feasible pool x.length (choose extra pool x menu) ∧ safe x (choose extra pool x menu) := by
  rcases sound extra pool x menu with e | h
  · rw [e]; exact ⟨hx, safe_refl x⟩
  · exact ⟨h.1, h.2.1⟩

theorem changes_iff (extra : Check) (pool x : Page) (menu : List Page) :
    choose extra pool x menu ≠ x ↔ ∃ y ∈ menu, beats extra pool x y := by
  unfold choose
  cases h : menu.find? (fun y => decide (beats extra pool x y)) with
  | none =>
    have hn := List.find?_eq_none.mp h
    simp only [decide_eq_true_eq] at hn
    simpa using hn
  | some y =>
    have he := List.find?_some h
    have hy : beats extra pool x y := of_decide_eq_true he
    have ne : y ≠ x := fun e => gain_irrefl x (e ▸ hy.2.2.1)
    exact iff_of_true ne ⟨y, List.mem_of_find?_eq_some h, hy⟩

/-- Exhaustive reference, meant for small pages. Generate every ordered page
of the required length, excluding reused threads while building the list. -/
def pages (pool : Page) : Nat → List Page
  | 0 => [[]]
  | k+1 => (pages pool k).flatMap fun p =>
    (pool.filter fun t => decide (t.thread ∉ p.map Tweet.thread)).map (· :: p)

theorem enumerates (pool : Page) (k : Nat) (p : Page) :
    p ∈ pages pool k ↔ feasible pool k p := by
  induction k generalizing p with
  | zero => cases p <;> simp [pages, feasible]
  | succ k ih =>
    cases p with
    | nil => simp [pages, feasible]
    | cons t ts =>
      simp [pages, List.mem_flatMap, List.mem_map, ih, feasible]
      grind

def exactRepair (extra : Check) (pool x : Page) :=
  choose extra pool x (pages pool x.length)

/-- A returned baseline certifies that no strict improvement satisfying the
chosen additional checks exists anywhere in the feasible family. -/
theorem complete (extra : Check) (pool x : Page) :
    exactRepair extra pool x ≠ x ↔ ∃ y, beats extra pool x y := by
  rw [exactRepair, changes_iff]
  constructor
  · rintro ⟨y, _, h⟩; exact ⟨y, h⟩
  · rintro ⟨y, h⟩; exact ⟨y, (enumerates ..).mpr h.1, h⟩

theorem no_universal_strict (extra : Check) (t : Tweet) :
    ¬ ∃ y, beats extra [t] [t] y := by
  rintro ⟨y,h⟩
  obtain ⟨l,_,m⟩ := h.1
  cases y with
  | nil => simp at l
  | cons u us =>
    have e : u = t := by simpa using m u (by simp)
    have z : us = [] := by simpa using l
    subst u; subst us
    exact gain_irrefl _ h.2.2.1

/-- A stable insertion sort with a decidable boolean comparison. -/
def place (before : Tweet → Tweet → Bool) (x : Tweet) : Page → Page
  | [] => [x]
  | y :: ys => if before x y then x :: y :: ys else y :: place before x ys

def sort (p : Page) (before : Tweet → Tweet → Bool) : Page :=
  p.foldr (place before) []

/-- This fast proposal scans tweets once after sorting by standalone score.
It requires both a new author and a new thread. The guard checks the result.
The scan is deliberately incomplete and can be replaced without affecting safety. -/
def fresh (pool : Page) (k : Nat) : Page :=
  let ordered := sort pool fun u v =>
    standalone u > standalone v || (standalone u == standalone v && u.id ≤ v.id)
  let chosen := ordered.foldl (fun (acc : Page) t =>
    if acc.any (fun u => u.author == t.author || u.thread == t.thread)
      then acc else t :: acc) []
  chosen.reverse.take k

def fast (extra : Check) (pool x : Page) := choose extra pool x [fresh pool x.length]

theorem fast_safe (extra : Check) (pool x : Page) (hx : feasible pool x.length x) :
    feasible pool x.length (fast extra pool x) ∧ safe x (fast extra pool x) :=
  dominates _ _ _ _ hx

/-- The conservative mode additionally keeps every frozen score by rank. -/
theorem tied_safe (pool x : Page) (menu : List Page) :
    (choose (tied pool) pool x menu).map (frozen pool) = x.map (frozen pool) := by
  rcases sound (tied pool) pool x menu with e | h
  · rw [e]
  · have eq := h.2.2.2
    simp only [tied, Bool.and_eq_true, decide_eq_true_eq] at eq
    exact eq.2.symm

end Pareto
