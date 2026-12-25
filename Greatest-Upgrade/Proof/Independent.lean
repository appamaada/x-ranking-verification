import Proof.Upgrade
import Proof.OptimalPair

/-!
A positive result on the same four-author graph. If each block's selection
depends only on its own scores, we can set every score in the other block
to zero. Global no-loss then forces each block individually to preserve
the baseline on every input. Final ordering need not be local.
-/
namespace ThreadChoice.Four
open Pointwise Monotone

/-- A local selector produces a full pair and only inspects its four scores. -/
def LocalPair (f : Policy) : Prop :=
  (∀ s, f s ∈ tier batch) ∧ (∀ s t, (∀ i, i < 4 → t i = s i) → f t = f s)

/-- The chosen sets are a union of two independent selections. The global
policy may permute these choices in any way on each profile. -/
def Independent (F : Policy) : Prop :=
  ∃ f g : Policy, LocalPair f ∧ LocalPair g ∧
    ∀ s, (F s).Perm (combine (f s) (g (right s)))

private theorem small {p : Page} (hp : p ∈ tier batch) {i : Nat} (h : i ∈ p) : i < 4 := by
  have v := ((tier_iff _ _).mp hp).1.1.1 h
  simp [batch] at v
  omega

private theorem score_local {s t : Score} {p : Page}
    (h : ∀ i, i < 4 → t i = s i) (hp : p ∈ tier batch) :
    totalScore t p = totalScore s p := by
  unfold totalScore
  rw [List.map_congr_left (fun i hi => h i (small hp hi))]

private theorem put_local {s t : Score} {p : Page} {x : Nat}
    (h : ∀ i, i < 4 → t i = s i) (hx : x < 4) (hp : ∀ i ∈ p, i < 4) :
    put t x p = put s x p := by
  induction p with
  | nil => rfl
  | cons y ys ih =>
    have hy := hp _ List.mem_cons_self
    have e : prior t x y = prior s x y := by
      apply Bool.eq_iff_iff.mpr
      unfold prior
      rw [decide_eq_true_eq,decide_eq_true_eq]
      simp only [ahead,h x hx,h y hy]
    have tail := ih (fun i hi => hp _ (List.mem_cons_of_mem _ hi))
    rw [put,put,e,tail]

private theorem rank_local {s t : Score} {p : Page}
    (h : ∀ i, i < 4 → t i = s i) (hp : ∀ i ∈ p, i < 4) :
    ranked t p = ranked s p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have tail : ∀ i ∈ xs, i < 4 := fun i hi => hp _ (List.mem_cons_of_mem _ hi)
    rw [ranked,ranked,ih tail]
    exact put_local h (hp _ List.mem_cons_self) fun i hi => tail i ((ranked_perm _ _).subset hi)

private theorem full (s : Score) : select batch s = reps batch s := by
  have len : (reps batch s).length = 2 := by
    have hm := reps_tier batch s
    rw [four_pages] at hm
    simp at hm
    grind
  rw [select,extra,len,show batch.limit = 2 from rfl]
  simp

private theorem baseline_local : LocalPair (select batch) := by
  constructor
  · intro s; rw [full]; exact reps_tier _ _
  · intro s t h
    have elig : ∀ i ∈ batch.eligible, i < 4 := by decide
    rw [full,full,reps,reps,rank_local h elig]
    exact rank_local h fun i hi => small
      (choose_mem _ _ (tier_nonempty batch)) hi

private theorem total_local {f : Policy} {s t : Score} (hf : LocalPair f)
    (h : ∀ i, i < 4 → t i = s i) : totalScore t (f t) = totalScore s (f s) := by
  rw [hf.2 s t h]
  exact score_local h (hf.1 s)

private theorem zero_total {f : Policy} {s : Score} (hf : LocalPair f)
    (h : ∀ i, i < 4 → s i = 0) : totalScore s (f s) = 0 := by
  rw [total_local (s := fun _ => 0) hf h]
  have cases := hf.1 (fun _ => 0)
  rw [four_pages] at cases
  simp at cases
  rcases cases with e|e|e|e <;> simp [e,totalScore] <;> grind

/-- Embed a single pair in block d, with all other scores zero. -/
private def solo (d : Nat) (s : Score) : Score := fun i =>
  if d ≤ i ∧ i < d+4 then s (i-d) else 0

private theorem solo_in (d : Nat) (s : Score) {i : Nat} (hi : i < 4) :
    solo d s (i+d) = s i := by
  simp [solo]; intro h; omega

private theorem solo_nn {s : Score} (d : Nat) (h : NN s) : Nonneg (solo d s) := by
  intro i _
  unfold solo
  split
  · apply h; simp [batch]; omega
  · exact Rat.le_refl

/-- Global author protection implies local protection. We need only the
score part of the global guarantee, even when the global order varies. -/
private theorem solo_protected {F f : Policy} (safe : Four.Safe F) (hf : LocalPair f)
    {d : Nat} (hd : d = 0 ∨ d = 4)
    (mem : ∀ s i, i < 4 → (i+d ∈ F (solo d s) ↔ i ∈ f s)) : Protected f := by
  refine ⟨fun s _ => hf.1 s,?_⟩
  intro s t _ _ i hi a ai up stay
  have bd := small (hf.1 s) hi
  have orig := (mem s i bd).mpr hi
  change i / 2 = a at ai
  have own : four.author (i+d) = a + d/2 := by change (i+d)/2 = _; omega
  have inc : ∀ j, solo d s j ≤ solo d t j := by
    intro j
    unfold solo
    split <;> first | exact up _ | exact Rat.le_refl
  have same : ∀ j, four.author j ≠ a + d/2 → solo d t j = solo d s j := by
    intro j hj
    change j / 2 ≠ _ at hj
    unfold solo
    split
    · exact stay _ (by change (j-d)/2 ≠ _; omega)
    · rfl
  obtain ⟨_,_,j,hj,aj,_,higher⟩ := safe.2 _ _ _ inc same (List.mem_map.mpr ⟨i+d,orig,own⟩)
  have pay := higher _ orig own
  change j / 2 = _ at aj
  have bj : j-d < 4 := by omega
  have eq : j-d+d = j := by omega
  refine ⟨j-d,(mem t (j-d) bj).mp (by rwa [eq]),by change (j-d)/2 = _; omega,?_⟩
  rw [solo_in d s bd,show solo d t j = t (j-d) by simpa only [eq] using solo_in d t bj] at pay
  exact pay

theorem independent_bound {F : Policy} (safe : Four.Safe F) (nl : Four.NoLoss F)
    (sep : Independent F) {s : Score} (nn : Nonneg s) :
    totalScore s (F s) ≤ totalScore s (bestPair s) + totalScore (right s) (bestPair (right s)) := by
  obtain ⟨f,g,hf,hg,parts⟩ := sep
  have sameL (t : Score) (i : Nat) (hi : i < 4) : solo 0 t i = t i := solo_in 0 t hi
  have sameR (t : Score) (i : Nat) (hi : i < 4) : right (solo 4 t) i = t i := solo_in 4 t hi
  have zeroL (t : Score) (i : Nat) (hi : i < 4) : solo 4 t i = 0 := by
    simp [solo,Nat.not_le.mpr hi]
  have zeroR (t : Score) (i : Nat) (_ : i < 4) : right (solo 0 t) i = 0 := by
    simp [solo,right]; intro h; omega
  have pf : Protected f := by
    apply solo_protected safe hf (d := 0) (Or.inl rfl)
    intro t i hi
    rw [(parts _).mem_iff,combine,hf.2 _ _ (sameL t),List.mem_append]
    simp only [Nat.add_zero]
    refine ⟨fun h => ?_,Or.inl⟩
    rcases h with l | r
    · exact l
    obtain ⟨j,_,eq⟩ := List.mem_map.mp r
    omega
  have pg : Protected g := by
    apply solo_protected safe hg (d := 4) (Or.inr rfl)
    intro t i hi
    rw [(parts _).mem_iff,combine,hg.2 _ _ (sameR t),List.mem_append]
    refine ⟨fun h => ?_,fun h => Or.inr (List.mem_map_of_mem h)⟩
    rcases h with l | r
    · have := small (hf.1 _) l; omega
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp r
    exact (show j = i by omega) ▸ hj
  have both (t : Score) (ht : Nonneg t) := nl t ht
  have lf : Pointwise.NoLoss f := by
    intro t ht
    have h := both _ (solo_nn 0 ht)
    rw [factor,total_perm _ (parts _),total_combine,
      total_local baseline_local (sameL t),zero_total baseline_local (zeroR t),
      total_local hf (sameL t),zero_total hg (zeroR t)] at h
    grind
  have lg : Pointwise.NoLoss g := by
    intro t ht
    have h := both _ (solo_nn 4 ht)
    rw [factor,total_perm _ (parts _),total_combine,
      total_local baseline_local (sameR t),zero_total baseline_local (zeroL t),
      total_local hg (sameR t),zero_total hf (zeroL t)] at h
    grind
  have left : NN s := by intro i hi; apply nn; simp [batch] at hi; simp [four]; omega
  have other : NN (right s) := by
    intro i hi
    exact nn (i+4) (by simp [batch] at hi; simp [four]; omega)
  rw [total_perm _ (parts _),total_combine]
  have a := bestPair_greatest pf lf left
  have b := bestPair_greatest pg lg other
  grind

theorem policy_independent : Independent (policy false) := by
  let f : Policy := fun s => block (diag s)
  have loc : LocalPair f := by
    constructor
    · intro s
      exact (show ∀ d, block d ∈ tier batch by rw [four_pages]; decide) _
    · intro s t h
      simp only [f,diag,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  refine ⟨f,f,loc,loc,fun s => ?_⟩
  simpa [mode,f] using assignment false s

/-- Among rules that choose each block independently, the sorted union
of the two Best Pair choices is greatest in total on every profile. -/
theorem independent_greatest {F : Policy} (safe : Four.Safe F) (nl : Four.NoLoss F)
    (sep : Independent F) {s : Score} (nn : Nonneg s) :
    totalScore s (F s) ≤ totalScore s (policy false s) := by
  rw [local_total]
  exact independent_bound safe nl sep nn

end ThreadChoice.Four
