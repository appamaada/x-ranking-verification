import Std

/-!
The anonymized sample uses one-based positions. A window (i,j] contains positions
i+1 through j. The four recurring authors first occur at 1, 26, 34 and 35.
All other authors occur once. Only five later posts can move when first
appearances and within-author order are fixed. See Reduction.lean.
-/
namespace Rolling

structure Plan where
  a : Nat  -- destination of post 36, by author 34
  b : Nat  -- destination of post 46, by author 1
  c : Nat  -- destination of post 79, by author 35
  d : Nat  -- destination of post 83, by author 1
  e : Nat  -- destination of post 89, by author 26
  deriving Repr, DecidableEq

def original : Plan := ⟨36,46,79,83,89⟩
def small    : Plan := ⟨36,46,79,89,83⟩
def medium   : Plan := ⟨46,36,83,89,79⟩
def large    : Plan := ⟨79,36,83,89,46⟩

def Plan.list (p : Plan) := [p.a,p.b,p.c,p.d,p.e]
def decode : List Nat → Plan
  | [a,b,c,d,e] => ⟨a,b,c,d,e⟩
  | _ => original  -- unreachable on permutations of the five destinations

@[simp] theorem decode_list (p : Plan) : decode p.list = p := rfl

def Legal (p : Plan) := p.list.Perm original.list ∧ p.b < p.d

def distance (x y : Nat) := (x-y)+(y-x)
def cost (p : Plan) :=
  max (distance 36 p.a) (max (distance 46 p.b) (max (distance 79 p.c)
      (max (distance 83 p.d) (distance 89 p.e))))

def choice (B : Nat) : Plan :=
  if B < 6 then original else if B < 10 then small else if B < 43 then medium else large

/-- Count a single occurrence inside a window. -/
def hit (i j x : Nat) := if i < x ∧ x ≤ j then 1 else 0
def present (n : Nat) := if n = 0 then 0 else 1

structure Profile where
  distinct : Nat
  peak : Nat
  squares : Nat
  deriving Repr, DecidableEq

/-- For equal lengths the denominators of the maximum share and HHI cancel. -/
def Better (u v : Profile) : Prop :=
  v.distinct ≤ u.distinct ∧ u.peak ≤ v.peak ∧ u.squares ≤ v.squares

instance (u v : Profile) : Decidable (Better u v) := by unfold Better; infer_instance

def fromCounts (x y z w : Nat) : Profile :=
  ⟨present x + present y + present z + present w,
   max (max x y) (max z w), x*x + y*y + z*z + w*w⟩

/-- Count each recurring author's posts directly at their destination positions. -/
def core (p : Plan) (i j : Nat) : Profile :=
  fromCounts (hit i j 1 + hit i j p.b + hit i j p.d)
             (hit i j 26 + hit i j p.e)
             (hit i j 34 + hit i j p.a)
             (hit i j 35 + hit i j p.c)

def marked : List Nat := [1,26,34,35,36,46,79,83,89]
def singletons (i j : Nat) :=
  j - i - marked.countP (fun x => decide (i < x ∧ x ≤ j))

def addSingles (s : Nat) (u : Profile) : Profile :=
  ⟨s + u.distinct, max (present s) u.peak, s + u.squares⟩

def window (p : Plan) (i j : Nat) := addSingles (singletons i j) (core p i j)

theorem addSingles_mono {u v : Profile} (s : Nat) (h : Better u v) :
    Better (addSingles s u) (addSingles s v) := by
  simp only [Better, addSingles] at *
  omega

/-- All 5,565 nonempty windows in one statement. -/
def Dominates (p q : Plan) :=
  ∀ i j : Nat, i < j → j ≤ 105 → Better (window p i j) (window q i j)

def grid := 0 :: marked
def cut (i : Nat) : Nat :=
  if i < 1 then 0 else if i < 26 then 1 else if i < 34 then 26 else
  if i < 35 then 34 else if i < 36 then 35 else if i < 46 then 36 else
  if i < 79 then 46 else if i < 83 then 79 else if i < 89 then 83 else 89

theorem cut_mem (i : Nat) : cut i ∈ grid := by
  unfold cut
  repeat first | decide | split

theorem cut_lt {x : Nat} (hx : x ∈ marked) (i : Nat) :
    cut i < x ↔ i < x := by
  simp [marked] at hx
  unfold cut
  repeat first | omega | split

theorem hit_cut {x : Nat} (hx : x ∈ marked) (i j : Nat) :
    hit (cut i) (cut j) x = hit i j x := by
  have h : x ≤ cut j ↔ x ≤ j := by have := cut_lt hx j; omega
  simp only [hit, cut_lt hx i, h]

theorem core_cut {p : Plan} (hp : Legal p) (i j : Nat) :
    core p (cut i) (cut j) = core p i j := by
  have mem : ∀ x ∈ p.list, x ∈ marked := by
    intro x h
    have := hp.1.mem_iff.mp h
    simp [Plan.list, original] at this
    simp [marked]
    omega
  have ha := mem p.a (by simp [Plan.list])
  have hb := mem p.b (by simp [Plan.list])
  have hc := mem p.c (by simp [Plan.list])
  have hd := mem p.d (by simp [Plan.list])
  have he := mem p.e (by simp [Plan.list])
  simp only [core, hit_cut ha, hit_cut hb, hit_cut hc, hit_cut hd, hit_cut he,
    hit_cut (show 1 ∈ marked by decide), hit_cut (show 26 ∈ marked by decide),
    hit_cut (show 34 ∈ marked by decide), hit_cut (show 35 ∈ marked by decide)]

def gridCheck (p q : Plan) : Bool :=
  grid.all fun i => grid.all fun j =>
    decide (Better (core p i j) (core q i j))

theorem grid_sound {p q : Plan} (hp : Legal p) (hq : Legal q)
    (test : gridCheck p q = true) : Dominates p q := by
  intro i j _ _
  unfold window
  apply addSingles_mono
  rw [← core_cut hp i j, ← core_cut hq i j]
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp test _ (cut_mem i)) _ (cut_mem j))

end Rolling
