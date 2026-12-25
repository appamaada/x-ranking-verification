import Proof.Ratio

/-!
A concrete obstruction to maximizing standalone relevance on every input.
The two policies we compare against keep a fixed matching, ranking its
tweets by descending score. The policy under test can choose any order.
-/
namespace ThreadChoice.Pointwise
open Monotone

/-- IDs 0,1 are Sacha on X,Y. IDs 2,3 are Ada on X,Y. -/
def batch : Batch := ⟨[0,1,2,3], fun i => i / 2, fun i => i % 2, 2⟩

def before : Score
  | 0 => 10
  | 1 => 1
  | 2 => 9
  | 3 => 2
  | _ => 0

def after : Score := fun i => if i = 1 then 4 else before i

theorem improvement :
    (∀ i, before i ≤ after i) ∧ (∀ i, batch.author i ≠ 0 → after i = before i) := by
  constructor
  · intro i
    by_cases h : i = 1
    · subst i; decide
    · rw [after,ite_eq_right h]; exact Rat.le_refl
  · intro i hi
    have ne : i ≠ 1 := fun e => hi (e ▸ (show batch.author 1 = 0 by decide))
    exact ite_eq_right ne

/-- Exact enumeration, including both orders of each matching. -/
theorem four_pages : tier batch = [[3,0],[2,1],[1,2],[0,3]] := by decide

/-- Validity and two authors suffice. We impose no sorting condition. -/
theorem in_tier {p : Page} (v : Valid batch p) (c : distinct batch p 2 = 2) :
    p ∈ tier batch := by
  have cap : p.length ≤ 2 := v.2.1
  rw [distinct,List.take_of_length_le cap] at c
  have eq := (firsts_sub batch.author p).eq_of_length_le (by omega)
  have uniq := firsts_unique batch.author p
  rw [eq] at uniq
  exact (tier_iff _ _).mpr ⟨⟨v,uniq⟩,fun q h =>
    Nat.le_trans h.1.2.1 (show 2 ≤ p.length from by rw [eq] at c; omega)⟩

/-- These scores are also the exact unrestricted maxima under coverage. -/
theorem optima : ∀ p ∈ tier batch,
    totalScore before p ≤ 12 ∧ totalScore after p ≤ 13 ∧
    (12 ≤ totalScore before p → 0 ∈ p) ∧
    (13 ≤ totalScore after p → 1 ∈ p ∧ ∀ i ∈ p, batch.author i = 0 → after i = 4) := by
  rw [four_pages]
  decide +kernel

/-- Maximizing both sums forces Sacha's best returned score from 10 to 4
even though the only input change is an increase in Sacha's own score. -/
theorem forced_drop {p q : Page}
    (vp : Valid batch p) (cp : distinct batch p 2 = 2)
    (vq : Valid batch q) (cq : distinct batch q 2 = 2)
    (hp : 12 ≤ totalScore before p) (hq : 13 ≤ totalScore after q) :
    (∃ i ∈ p, batch.author i = 0 ∧ before i = 10) ∧
    (∃ i ∈ q, batch.author i = 0 ∧ after i = 4) ∧
    (∀ i ∈ q, batch.author i = 0 → after i = 4) := by
  have a := (optima p (in_tier vp cp)).2.2.1 hp
  have b := (optima q (in_tier vq cq)).2.2.2 hq
  exact ⟨⟨0,a,rfl,rfl⟩,⟨1,b.1,rfl,rfl⟩,b.2⟩

abbrev Policy := Score → Page

/-- The two original guarantees on this fixed, fully eligible batch. -/
def Safe (f : Policy) : Prop :=
  (∀ s, Valid batch (f s) ∧ ∀ p, Valid batch p →
    p.length ≤ (f s).length ∧ ∀ k, distinct batch p k ≤ distinct batch (f s) k) ∧
  (∀ s t a, (∀ i, s i ≤ t i) → (∀ i, batch.author i ≠ a → t i = s i) →
    a ∈ (f s).map batch.author →
    a ∈ (f t).map batch.author ∧
    1 + ((f t).map batch.author).idxOf a ≤ 1 + ((f s).map batch.author).idxOf a ∧
    ∃ y ∈ f t, batch.author y = a ∧
      (∀ z ∈ f t, batch.author z = a → t z ≤ t y) ∧
      (∀ z ∈ f s, batch.author z = a → s z ≤ t y))

private theorem full {p : Page} (hp : p ∈ tier batch) :
    p.length = 2 ∧ distinct batch p 2 = 2 := by
  exact (show ∀ p ∈ tier batch, p.length = 2 ∧ distinct batch p 2 = 2 by
    rw [four_pages]; decide) _ hp

private theorem fixed_sorted {p : Page} (h : p ∈ tier batch) (s : Score) :
    (ranked s p).Pairwise (ahead s) := by
  have nd := ((tier_iff _ _).mp (tier_perm (ranked_perm s p) h)).1.2
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at nd
  exact ((ranked_order s p).and nd).imp fun h => h.1.resolve_left
    (fun e => h.2 (congrArg _ e))

private theorem only_one : ∀ p ∈ tier batch, ∀ i ∈ p, ∀ j ∈ p,
    batch.author i = batch.author j → i = j := by rw [four_pages]; decide

/-- This policy fixes the underlying assignment, but sorts the chosen
tweets by current score. It protects both author rank and best score. -/
def fixed (p : Page) : Policy := fun s => ranked s p

theorem fixed_safe {p : Page} (h : p ∈ tier batch) : Safe (fixed p) := by
  have member : ∀ s, fixed p s ∈ tier batch := fun s => tier_perm (ranked_perm s _) h
  have good := fun s => ((tier_iff _ _).mp (member s)).1
  have cmp : ∀ s t, Better s (fixed p s) (fixed p t) := by
    intro s t i hi out
    exact (out ((ranked_perm s p).symm.subset ((ranked_perm t p).subset hi))).elim
  constructor
  · intro s
    refine ⟨(good s).1,?_⟩
    intro q v
    have n : q.length ≤ 2 := v.2.1
    have m := (full (member s)).1
    refine ⟨by omega,?_⟩
    intro k
    have nd := ((List.take_sublist k (fixed p s)).map _).nodup (good s).2
    rw [distinct,distinct,firsts_id nd,List.length_take]
    have := (firsts_sub batch.author (q.take k)).length_le
    rw [List.length_take] at this
    omega
  · intro s t a inc stay was
    obtain ⟨x,hx,ax⟩ := List.mem_map.mp was
    obtain ⟨y,hy,ay,up,ranked⟩ := representative (good s).2 (good t).2
      (cmp s t) (cmp t s) inc stay hx ax
    rw [rank_idxOf_at_front (xs := fixed p t) (fixed_sorted h t) (good t).2 hy [],
        rank_idxOf_at_front (xs := fixed p s) (fixed_sorted h s) (good s).2 hx [],
        List.append_nil,List.append_nil,ax,ay] at ranked
    refine ⟨List.mem_map.mpr ⟨y,hy,ay⟩,ranked,y,hy,ay,?_,?_⟩
    · intro z hz az
      rw [only_one _ (member t) z hz y hy (az.trans ay.symm)]
      exact Rat.le_refl
    · intro z hz az
      rw [only_one _ (member s) z hz x hx (az.trans ax.symm)]
      exact up

theorem first_safe : Safe (fixed [0,3]) := fixed_safe (by rw [four_pages]; decide)
theorem second_safe : Safe (fixed [1,2]) := fixed_safe (by rw [four_pages]; decide)

theorem attained :
    totalScore before (fixed [0,3] before) = 12 ∧
    totalScore after (fixed [1,2] after) = 13 := by decide +kernel

theorem safe_coverage {f : Policy} (hf : Safe f) (s : Score) :
    distinct batch (f s) 2 = 2 := by
  have v := hf.1 s
  have h : [0,3] ∈ tier batch := by rw [four_pages]; decide
  have lo := (v.2 _ ((tier_iff _ _).mp h).1.1).2 2
  rw [(full h).2] at lo
  exact Nat.le_antisymm (Nat.le_trans (firsts_sub batch.author ((f s).take 2)).length_le
    (List.length_take_le _ _)) lo

/-- No safe policy can win even these two comparisons. This conclusion
allows arbitrary ordering and follows already from best-score protection. -/
theorem cannot_dominate_both {f : Policy} (hf : Safe f) :
    ¬ (totalScore before (fixed [0,3] before) ≤ totalScore before (f before) ∧
       totalScore after (fixed [1,2] after) ≤ totalScore after (f after)) := by
  intro wins
  rw [attained.1,attained.2] at wins
  obtain ⟨⟨x,hx,ax,ten⟩,_,drop⟩ := forced_drop (hf.1 before).1 (safe_coverage hf before)
    (hf.1 after).1 (safe_coverage hf after) wins.1 wins.2
  have old : 0 ∈ (f before).map batch.author := List.mem_map.mpr ⟨x,hx,ax⟩
  obtain ⟨_,_,y,hy,ay,_,up⟩ := hf.2 before after 0 improvement.1 improvement.2 old
  have bad := up x hx ax
  rw [ten,drop _ hy ay] at bad
  exact (show ¬ (10 : Rat) ≤ 4 by decide +kernel) bad

/-- There is no single policy that maximizes total standalone relevance
on every input, even when compared only to other policies satisfying both
guarantees on this same fixed batch. -/
theorem no_pointwise_optimum :
    ¬ ∃ f : Policy, Safe f ∧ ∀ g : Policy, Safe g → ∀ s,
      totalScore s (g s) ≤ totalScore s (f s) := by
  rintro ⟨f,hf,best⟩
  exact cannot_dominate_both hf ⟨best _ first_safe before,best _ second_safe after⟩

end ThreadChoice.Pointwise
