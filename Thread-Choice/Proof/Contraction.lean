import Proof.Page

/-!
Removing unchosen candidates leaves the representatives unchanged if
thread IDs, author IDs, scores, tie order and the page limit stay fixed.
The input ordering can change. Eligibility need only shrink by membership.
-/
namespace ThreadChoice
open Monotone

/-- Two optimal sets cannot differ. A first missing tweet in one list
would need to lose to a tweet in the other list, which in turn would
have to lose to an even earlier missing tweet in the first list. -/
private theorem included {s : Score} {xs ys : Page} (sorted : xs.Pairwise (ahead s))
    (best : Better s xs ys) (other : Better s ys xs) : xs ⊆ ys := by
  intro z hz
  apply Classical.byContradiction
  intro absent
  let diff := xs.filter fun x => decide (x ∉ ys)
  have present : z ∈ diff := by simp [diff, hz, absent]
  have ord : diff.Pairwise (ahead s) := sorted.filter _
  cases e : diff with
  | nil => rw [e] at present; contradiction
  | cons x rest =>
    have first : x ∈ diff := by simp [e]
    obtain ⟨hx,missing⟩ := List.mem_filter.mp first
    obtain ⟨y,hy,out,win⟩ := other x hx (of_decide_eq_true missing)
    obtain ⟨w,hw,gone,above⟩ := best y hy out
    have mem : w ∈ diff := by simp [diff, hw, gone]
    rw [e] at mem ord
    have cmp : w = x ∨ ahead s x w :=
      (List.mem_cons.mp mem).imp_right ((List.pairwise_cons.mp ord).1 w)
    unfold ahead at win above cmp
    grind

theorem optimal_eq {s : Score} {xs ys : Page}
    (ord : xs.Pairwise (ahead s)) (ord' : ys.Pairwise (ahead s))
    (best : Better s xs ys) (other : Better s ys xs) : xs = ys := by
  have unique : ∀ {zs : Page}, zs.Pairwise (ahead s) → zs.Nodup := by
    intro zs sorted
    exact List.nodup_iff_pairwise_ne.mpr
      (sorted.imp (by intro x y h eq; subst y; simp [ahead] at h))
  have perm := (List.perm_ext_iff_of_nodup (unique ord) (unique ord')).mpr
    (fun _ => ⟨fun h => included ord best other h, fun h => included ord' other best h⟩)
  exact List.Perm.eq_of_pairwise (by unfold ahead; grind) ord ord' perm

/-- The selected matching is contraction-consistent. All matchings in
the smaller pool were feasible before. The previous optimum still fits,
so each optimum belongs to both maximum-cardinality tiers. -/
theorem reps_restrict {b : Batch} {s : Score} {xs : Page}
    (sub : xs ⊆ b.eligible) (keep : reps b s ⊆ xs) :
    reps {b with eligible := xs} s = reps b s := by
  let c := {b with eligible := xs}
  have widen : ∀ ys, Match c ys → Match b ys := by
    intro ys h
    exact ⟨⟨h.1.1.trans sub,h.1.2⟩,h.2⟩
  have retained : reps b s ∈ tier c := by
    have h := reps_match b s
    exact (tier_iff _ _).mpr ⟨⟨⟨keep,h.1.2⟩,h.2⟩,
      fun ys hy => reps_max b s ys (widen ys hy)⟩
  have reverse : reps c s ∈ tier b := by
    have bound := reps_max c s _ ((tier_iff _ _).mp retained).1
    exact (tier_iff _ _).mpr ⟨widen _ (reps_match c s),
      fun ys hy => Nat.le_trans (reps_max b s ys hy) bound⟩
  exact optimal_eq (reps_sorted c s) (reps_sorted b s)
    (reps_opt c s _ retained) (reps_opt b s _ reverse)

end ThreadChoice
