import Pareto
namespace Pareto

/-- All candidates eligible. No shortlist exclusions. Use stable order for
equal frozen scores. Within-author raw scores in each example are distinct. -/
def baseline (pool : Page) (cap : Nat) : Page :=
  let sorted := sort pool fun u v => frozen pool u ≥ frozen pool v
  (sorted.eraseDupsBy (fun u v => u.thread == v.thread)).take cap

def seven : Page := [
  ⟨101,1,101,95,false⟩, ⟨102,1,102,70,false⟩,
  ⟨201,2,201,89,false⟩, ⟨202,2,201,90,true⟩, ⟨203,2,101,94,true⟩,
  ⟨301,3,101,96,true⟩, ⟨303,3,102,92,true⟩]

def ten : Page := [
  ⟨101,1,101,95,false⟩, ⟨102,1,102,231/8,false⟩, ⟨202,2,201,55,true⟩,
  ⟨201,2,201,105/2,false⟩, ⟨303,3,102,70,true⟩,
  ⟨203,2,101,94,true⟩, ⟨204,2,101,90,true⟩,
  ⟨301,3,101,96,true⟩, ⟨302,3,101,92,true⟩, ⟨304,3,101,88,true⟩]

def x7 : Page := [⟨101,1,101,95,false⟩,⟨102,1,102,70,false⟩,⟨202,2,201,90,true⟩]
def y7 : Page := [⟨101,1,101,95,false⟩,⟨201,2,201,89,false⟩,⟨303,3,102,92,true⟩]
def x10 : Page := [⟨101,1,101,95,false⟩,⟨102,1,102,231/8,false⟩,⟨202,2,201,55,true⟩]
def y10 : Page := [⟨101,1,101,95,false⟩,⟨201,2,201,105/2,false⟩,⟨303,3,102,70,true⟩]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem seven_input :
    baseline seven 35 = x7 ∧ feasible seven 3 x7 ∧ fresh seven 3 = y7 := by
  decide +kernel

theorem seven_win :
    beats strong seven x7 y7 ∧ allSix x7 y7 ∧ protectedOrder x7 y7 ∧
    total x7 = 465/2 ∧ total y7 = 253 ∧ utility x7 = 825/4 ∧ utility y7 = 253 ∧
    (x7.map (frozen seven)).sum = 2895/16 ∧ (y7.map (frozen seven)).sum = 2833/16 := by
  decide +kernel

theorem ten_input :
    baseline ten 35 = x10 ∧ feasible ten 3 x10 ∧ fresh ten 3 = y10 := by
  decide +kernel

theorem ten_win :
    beats (tied ten) ten x10 y10 ∧ allSix x10 y10 ∧ protectedOrder x10 y10 ∧
    total x10 = 1321/8 ∧ total y10 = 200 ∧ utility x10 = 9875/64 ∧ utility y10 = 200 ∧
    x10.map (frozen ten) = [95,1155/64,1155/64] ∧
    x10.map (frozen ten) = y10.map (frozen ten) := by
  decide +kernel

theorem fast_returns {extra : Check} {pool x y : Page} (hp : fresh pool x.length = y)
    (h : beats extra pool x y) : fast extra pool x = y := by
  simp [fast, hp, choose, List.find?, h]

theorem actual_strict :
    let x := baseline seven 35
    let y := fast strong seven x
    y = y7 ∧ allSix x y ∧ protectedOrder x y := by
  dsimp only
  rw [seven_input.1, fast_returns (x := x7) seven_input.2.2 seven_win.1]
  exact ⟨rfl, seven_win.2.1, seven_win.2.2.1⟩

theorem actual_preserving :
    let x := baseline ten 35
    let y := fast (tied ten) ten x
    y = y10 ∧ allSix x y ∧ protectedOrder x y ∧
    x.map (frozen ten) = y.map (frozen ten) := by
  dsimp only
  rw [ten_input.1, fast_returns (x := x10) ten_input.2.2 ten_win.1]
  exact ⟨rfl, ten_win.2.1, ten_win.2.2.1, ten_win.2.2.2.2.2.2.2.2⟩

theorem conservative_declines_strict_winners :
    fast (tied seven) seven x7 = x7 := by
  have diff : x7.map (frozen seven) ≠ y7.map (frozen seven) := by decide +kernel
  have h : fresh seven x7.length = y7 := seven_input.2.2
  simp [fast, h, choose, List.find?, beats, tied, diff]

end Pareto

namespace Pareto

/-- All feasible baselines are preserved or improved in all six groups at
once, even imposing identical frozen scores at each position. -/
theorem conservative (pool x : Page) (menu : List Page)
    (hx : feasible pool x.length x) :
    let y := choose (tied pool) pool x menu
    feasible pool x.length y ∧ safe x y ∧ x.map (frozen pool) = y.map (frozen pool) ∧
    (y = x ∨ (allSix x y ∧ protectedOrder x y)) := by
  dsimp only
  have h := dominates (tied pool) pool x menu hx
  refine ⟨h.1,h.2,(tied_safe pool x menu).symm,?_⟩
  rcases sound (tied pool) pool x menu with e | g
  · exact Or.inl e
  · have eq := g.2.2.2
    simp only [tied, strong, Bool.and_eq_true, decide_eq_true_eq] at eq
    exact Or.inr eq.1

/-- When all frozen scores are distinct, preserving every slot's score rules
out any membership OR ordering change. No separation margin is assumed. -/
theorem rigidity (pool x y : Page)
    (inj : ∀ a ∈ pool, ∀ b ∈ pool, frozen pool a = frozen pool b → a = b)
    (hx : ∀ t ∈ x, t ∈ pool) (hy : ∀ t ∈ y, t ∈ pool)
    (eq : x.map (frozen pool) = y.map (frozen pool)) :
    x = y := by
  induction x generalizing y with
  | nil => simpa using eq.symm
  | cons a xs ih =>
    cases y with
    | nil => simp at eq
    | cons b ys =>
      simp only [List.map_cons, List.cons.injEq] at eq
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨inj a (hx a (by simp)) b (hy b (by simp)) eq.1,
        ih ys (fun t m => hx t (by simp [m])) (fun t m => hy t (by simp [m])) eq.2⟩

/-- A single executable rule, universally safe and nontrivial. -/
def policy (pool x : Page) := fast (tied pool) pool x

theorem strict_pareto :
    (∀ pool x, feasible pool x.length x →
      feasible pool x.length (policy pool x) ∧ safe x (policy pool x) ∧
      x.map (frozen pool) = (policy pool x).map (frozen pool) ∧
      (policy pool x = x ∨ (allSix x (policy pool x) ∧ protectedOrder x (policy pool x)))) ∧
    (∃ pool, let x := baseline pool 35
             feasible pool x.length x ∧ allSix x (policy pool x)) := by
  refine ⟨fun pool x hx => conservative pool x _ hx, ten, ?_⟩
  dsimp only
  exact ⟨by rw [ten_input.1]; exact ten_input.2.1, actual_preserving.2.1⟩

end Pareto
namespace Pareto

theorem sort_mem (p : Page) (cmp : Tweet → Tweet → Bool) (t : Tweet) :
    t ∈ sort p cmp → t ∈ p := by
  have place_mem (x : Tweet) (xs : Page) : t ∈ place cmp x xs → t ∈ x :: xs := by
    induction xs with
    | nil => simp [place]
    | cons y ys ih =>
      rw [place]
      split
      · exact fun h => h
      · simp only [List.mem_cons] at ih ⊢; grind
  unfold sort
  induction p with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons]
    intro h
    exact List.mem_cons.mpr ((List.mem_cons.mp (place_mem _ _ h)).imp_right ih)

theorem thread_filter (n : Nat) (p : Page) (bound : p.length ≤ n) :
    let q := p.eraseDupsBy (fun u v => u.thread == v.thread)
    (q.map Tweet.thread).Nodup ∧ ∀ t ∈ q, t ∈ p := by
  induction n generalizing p with
  | zero =>
    have : p = [] := by simpa using bound
    simp [this]
  | succ n ih =>
    cases p with
    | nil => simp
    | cons t ts =>
      let r := ts.filter (fun u => decide ((u.thread == t.thread) = false))
      have hr : r.length ≤ n := Nat.le_trans (List.length_filter_le _ _) (by simpa using bound)
      obtain ⟨nd,sub⟩ := ih r hr
      dsimp only
      rw [List.eraseDupsBy_cons, List.map_cons, List.nodup_cons]
      refine ⟨⟨?_,nd⟩,?_⟩
      · intro h
        obtain ⟨s,m,f⟩ := List.mem_map.mp h
        have no := (List.mem_filter.mp (sub s m)).2
        simp [f] at no
      · intro s h
        exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right
          (fun m => (List.mem_filter.mp (sub s m)).1))

theorem baseline_feasible (pool : Page) (cap : Nat) :
    feasible pool (baseline pool cap).length (baseline pool cap) := by
  let cmp := fun u v => decide (frozen pool u ≥ frozen pool v)
  obtain ⟨nd,sub⟩ := thread_filter _ (sort pool cmp) (Nat.le_refl _)
  refine ⟨rfl,?_,?_⟩
  · unfold baseline
    rw [List.map_take]
    exact List.Nodup.sublist (List.take_sublist _ _) nd
  · intro t h
    exact sort_mem pool cmp t (sub t (List.mem_of_mem_take h))

/-- Whole policy compared with the modeled baseline for any pool and cap,
including empty pages. The strict example is evaluated by actual_preserving. -/
theorem every_input (pool : Page) (cap : Nat) :
    let x := baseline pool cap
    let y := policy pool x
    feasible pool x.length y ∧ safe x y ∧ x.map (frozen pool) = y.map (frozen pool) ∧
    (y = x ∨ (allSix x y ∧ protectedOrder x y)) :=
  strict_pareto.1 _ _ (baseline_feasible pool cap)

theorem first_cannot_rise (t : Tweet) (ts y : Page) :
    ¬ (∀ a ∈ authors (t :: ts), first y a < first (t :: ts) a) := by
  intro h
  have z := h t.author (by simp [authors])
  simp [first, List.idxOf, List.findIdx_cons] at z

end Pareto
