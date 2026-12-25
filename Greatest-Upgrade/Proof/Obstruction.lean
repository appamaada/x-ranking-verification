import Proof.Preserve

/-!
Two profiles differing only in one tweet. Any rule that matches the
first witness at the first profile and the second witness at the
second profile must reduce the improving author's displayed score.
-/
namespace ThreadChoice.Four
open Monotone

def before : Score
  | 0 | 1 => 22
  | 2 => 21
  | 3 => 1
  | 4 => 10
  | 5 => 1
  | 6 => 9
  | 7 => 2
  | _ => 0

def after : Score := fun i => if i = 5 then 4 else before i

theorem raises :
    Nonneg before ∧ Nonneg after ∧ (∀ i, before i ≤ after i) ∧
      (∀ i, four.author i ≠ 2 → after i = before i) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Nonneg; decide +kernel
  · unfold Nonneg; decide +kernel
  · intro i
    by_cases h : i = 5
    · subst i; decide +kernel
    · simp [after,h]
  · intro i hi
    have ne : i ≠ 5 := fun e => hi (e ▸ (show four.author 5 = 2 by decide))
    simp [after,ne]

theorem totals :
    totalScore before (select four before) = 35 ∧
    totalScore after (select four after) = 35 ∧
    totalScore before (policy false before) = 55 ∧
    totalScore after (policy false after) = 55 ∧
    totalScore before (policy true before) = 53 ∧
    totalScore after (policy true after) = 56 := by
  rw [factor,factor]
  decide +kernel

/-- All full-coverage alternatives, regardless of display order. -/
theorem frontier {p : Page} (hp : p ∈ tier four) :
    totalScore before p ≤ 55 ∧ totalScore after p ≤ 56 ∧
    (55 ≤ totalScore before p → 4 ∈ p) ∧
    (56 ≤ totalScore after p → 4 ∉ p ∧ 5 ∈ p) := by
  obtain ⟨l,hl,r,hr,perm⟩ := split_four p hp
  have check : ∀ a ∈ tier Pointwise.batch, ∀ b ∈ tier Pointwise.batch,
      totalScore before (combine a b) ≤ 55 ∧ totalScore after (combine a b) ≤ 56 ∧
      (55 ≤ totalScore before (combine a b) → 4 ∈ combine a b) ∧
      (56 ≤ totalScore after (combine a b) → 4 ∉ combine a b ∧ 5 ∈ combine a b) := by
    simp only [Pointwise.four_pages]
    decide +kernel
  rw [total_perm _ perm,total_perm after perm,perm.mem_iff,perm.mem_iff (a := 5)]
  exact check l hl r hr

/-- Even a rule checked only at these two inputs must fail one target.
It need not be score-sorted, nor respect rank, nor dominate Thread Choice.
We only require coverage at these inputs and the improving author's score. -/
theorem incompatible {p q : Page} (old : p ∈ tier four) (new : q ∈ tier four)
    (keep : ∀ i ∈ p, four.author i = 2 →
      ∃ j ∈ q, four.author j = 2 ∧ before i ≤ after j) :
    ¬ (totalScore before (policy false before) ≤ totalScore before p ∧
       totalScore after (policy true after) ≤ totalScore after q) := by
  rw [totals.2.2.1,totals.2.2.2.2.2]
  rintro ⟨hp,hq⟩
  have prev := (frontier old).2.2.1 hp
  have diff := (frontier new).2.2.2 hq
  obtain ⟨j,hj,h,up⟩ := keep 4 prev rfl
  change j / 2 = 2 at h
  have ne : j ≠ 4 := fun e => diff.1 (e ▸ hj)
  have eq : j = 5 := by omega
  rw [eq] at up
  exact (show ¬ before 4 ≤ after 5 by decide +kernel) up

abbrev Rule := Score → Page

def Sorted (f : Rule) := ∀ s, (f s).Pairwise (ahead s)

def Improves (g f : Rule) :=
  ∀ s, Nonneg s → totalScore s (f s) ≤ totalScore s (g s)

theorem no_common_upper {g : Rule} (hg : Safe g) :
    ¬ (Improves g (policy false) ∧ Improves g (policy true)) := by
  rintro ⟨one,two⟩
  have keep : ∀ i ∈ g before, four.author i = 2 →
      ∃ j ∈ g after, four.author j = 2 ∧ before i ≤ after j := by
    intro i hi author
    obtain ⟨_,_,j,hj,aj,_,up⟩ :=
      hg.2 before after 2 raises.2.2.1 raises.2.2.2 (List.mem_map.mpr ⟨i,hi,author⟩)
    exact ⟨j,hj,aj,up i hi author⟩
  exact incompatible (safe_tier hg before) (safe_tier hg after) keep
    ⟨one _ raises.1,two _ raises.2.1⟩

/-- Both competitors protect rank and score, dominate the baseline
everywhere, and sort by score then stable ID. A common upper bound is
impossible even allowing the proposed winner to use arbitrary order. -/
theorem no_greatest_even_sorted :
    ¬ ∃ g : Rule, Safe g ∧ ∀ f : Rule, Safe f → NoLoss f → Sorted f → Improves g f := by
  rintro ⟨g,h,best⟩
  exact no_common_upper h ⟨best _ (policy_safe false) (no_loss false) (priority false),
    best _ (policy_safe true) (no_loss true) (priority true)⟩

/-- The direct analogue of the two-author greatest-upgrade claim fails. -/
theorem no_greatest :
    ¬ ∃ g : Rule, Safe g ∧ NoLoss g ∧ ∀ f : Rule, Safe f → NoLoss f → Improves g f := by
  rintro ⟨g,h,_,best⟩
  exact no_greatest_even_sorted ⟨g,h,fun f hf nf _ => best f hf nf⟩

end ThreadChoice.Four
