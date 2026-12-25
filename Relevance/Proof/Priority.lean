import Proof.Choices
import Proof.Monotone

/-!
Select the lexicographically best maximum matching. At every priority step
a competing matching either stays in contention, or loses to the tweet
being fixed at that step. This directly proves the exchange certificate
needed by the monotonicity theorem.
-/
namespace ThreadChoice
open Monotone

def prior (s : Score) (x y : Nat) := decide (x = y ∨ ahead s x y)
/-- Structurally recursive priority sort so the kernel can evaluate
small examples. The score and ID define a total order. -/
def put (s : Score) (x : Nat) : Page → Page
  | [] => [x]
  | y :: ys => if prior s x y then x :: y :: ys else y :: put s x ys

def ranked (s : Score) : Page → Page
  | [] => []
  | x :: xs => put s x (ranked s xs)

theorem put_perm (s : Score) (x : Nat) (xs : Page) : (put s x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

theorem put_order (s : Score) (x : Nat) (xs : Page)
    (ord : xs.Pairwise (fun a b => a = b ∨ ahead s a b)) :
    (put s x xs).Pairwise (fun a b => a = b ∨ ahead s a b) := by
  induction xs with
  | nil => simp [put]
  | cons y ys ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    rw [put]
    split
    · rename_i h
      have xy := of_decide_eq_true h
      apply List.pairwise_cons.mpr
      refine ⟨?_,ord⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | m
      · exact xy
      · have yz := le z m
        unfold ahead at xy yz ⊢
        grind
    · rename_i h
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro z hz
      rcases List.mem_cons.mp ((put_perm s x ys).subset hz) with rfl | m
      · simp only [prior,ahead] at h
        unfold ahead
        grind
      · exact le z m

theorem ranked_perm (s : Score) (xs : Page) : (ranked s xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (put_perm _ _ _).trans (ih.cons x)

theorem ranked_order (s : Score) (xs : Page) :
    (ranked s xs).Pairwise (fun x y => x = y ∨ ahead s x y) := by
  induction xs with
  | nil => simp [ranked]
  | cons x xs ih => exact put_order _ _ _ ih

def reps (b : Batch) (s : Score) :=
  ranked s (choose (ranked s b.eligible) (tier b))

theorem choose_wins {s : Score} {order : Page}
    (sorted : order.Pairwise (fun x y => x = y ∨ ahead s x y))
    {fs : List Page} {alt : Page} (member : alt ∈ fs)
    {y : Nat} (hy : y ∈ alt) (inOrder : y ∈ order) (out : y ∉ choose order fs) :
    ∃ x ∈ choose order fs, x ∉ alt ∧ ahead s x y := by
  induction order generalizing fs with
  | nil => contradiction
  | cons x xs ih =>
    rw [choose] at out ⊢
    rw [List.pairwise_cons] at sorted
    have ch := (narrow_iff x _ _).mp
      (choose_mem xs _ (narrow_ne x (List.ne_nil_of_mem member)))
    have ne : x ≠ y := by
      intro eq
      subst y
      exact out (ch.2 ⟨alt,member,hy⟩)
    have rest := (List.mem_cons.mp inOrder).resolve_left (Ne.symm ne)
    by_cases keep : alt ∈ narrow x fs
    · exact ih sorted.2 keep rest out
    · have possible : ∃ zs ∈ fs, x ∈ zs := by
        by_cases no : ∃ zs ∈ fs, x ∈ zs
        · exact no
        · exact (keep ((narrow_iff x _ _).mpr ⟨member,fun h => (no h).elim⟩)).elim
      have excluded : x ∉ alt := fun h =>
        keep ((narrow_iff x _ _).mpr ⟨member,fun _ => h⟩)
      exact ⟨x,ch.2 possible,excluded,(sorted.1 y rest).resolve_left ne⟩

theorem tier_perm {b : Batch} {xs ys : Page} (p : xs.Perm ys) (h : ys ∈ tier b) :
    xs ∈ tier b := by
  obtain ⟨⟨⟨pool,cap,conv⟩,auth⟩,hi⟩ := (tier_iff _ _).mp h
  apply (tier_iff _ _).mpr
  rw [p.length_eq]
  exact ⟨⟨⟨fun _ h => pool (p.subset h), by rwa [p.length_eq],
    (p.map b.thread).nodup_iff.mpr conv⟩,(p.map b.author).nodup_iff.mpr auth⟩,hi⟩

theorem reps_tier (b : Batch) (s : Score) : reps b s ∈ tier b :=
  tier_perm (ranked_perm _ _) (choose_mem _ _ (tier_nonempty _))

theorem reps_match (b : Batch) (s : Score) : Match b (reps b s) :=
  ((tier_iff _ _).mp (reps_tier b s)).1

theorem reps_max (b : Batch) (s : Score) :
    ∀ ys, Match b ys → ys.length ≤ (reps b s).length :=
  ((tier_iff _ _).mp (reps_tier b s)).2

theorem reps_opt (b : Batch) (s : Score) : ∀ ys ∈ tier b, Better s (reps b s) ys := by
  intro ys possible y hy out
  have pool := ((tier_iff _ _).mp possible).1.1.1 hy
  let ord := ranked s b.eligible
  have p : (reps b s).Perm (choose ord (tier b)) := ranked_perm _ _
  obtain ⟨x,hx,hno,win⟩ := choose_wins (ranked_order s b.eligible) possible hy
    ((ranked_perm _ _).mem_iff.mpr pool) (fun h => out (p.mem_iff.mpr h))
  exact ⟨x,p.mem_iff.mpr hx,hno,win⟩

theorem reps_sorted (b : Batch) (s : Score) : (reps b s).Pairwise (ahead s) := by
  have nd := (reps_match b s).2
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_iff_getElem] at nd
  have ord : (reps b s).Pairwise (fun x y => x = y ∨ ahead s x y) := ranked_order _ _
  rw [List.pairwise_iff_getElem] at ord ⊢
  intro i j hi hj lt
  exact (ord i j hi hj lt).resolve_left (fun e => nd i j hi hj lt (congrArg _ e))

end ThreadChoice
