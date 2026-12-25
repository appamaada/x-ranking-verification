import Proof.Anchor
import Proof.Gap
import Proof.StepSize

/-!
For any number of authors and threads, a fixed full author set and
nonnegative rational scores. If every alternative assignment hurts
someone at this input, a no-loss rule protecting displayed scores has
to keep the baseline assignment. It need not use the baseline order.
-/
namespace ThreadChoice.Rigid

def NN (b : Batch) (s : Score) := ∀ i ∈ b.eligible, 0 ≤ s i

/-- Only the score part of improvement protection is needed. -/
structure Upgrade (b : Batch) (f : Score → Page) : Prop where
  feasible : ∀ s, NN b s → f s ∈ tier b
  noLoss : ∀ s, NN b s → totalScore s (select b s) ≤ totalScore s (f s)
  protect : ∀ s t, NN b s → NN b t → ∀ i ∈ f s, (∀ j, s j ≤ t j) →
    (∀ j, b.author j ≠ b.author i → t j = s j) →
    ∃ k ∈ f t, b.author k = b.author i ∧ s i ≤ t k

def Unbeaten (b : Batch) (s : Score) :=
  ∀ ys ∈ tier b, ¬ ys.Perm (reps b s) →
    ∃ i ∈ reps b s, ∃ j ∈ ys, b.author i = b.author j ∧ s j < s i

variable {b : Batch} {s : Score} {f : Score → Page}

private theorem perm_sum (t : Score) {xs ys : Page} (p : xs.Perm ys) :
    totalScore t xs = totalScore t ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [totalScore] at ih ⊢; grind
  | swap x y l => simp [totalScore]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem uniq {xs : Page} (nd : (xs.map b.author).Nodup)
    {i j : Nat} (hi : i ∈ xs) (hj : j ∈ xs) (eq : b.author i = b.author j) :
    i = j := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_iff_getElem] at nd
  obtain ⟨a,ha,ea⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨c,hc,ec⟩ := List.mem_iff_getElem.mp hj
  rcases Nat.lt_trichotomy a c with h|h|h
  · exact (nd a c ha hc h (by rw [ea,ec,eq])).elim
  · subst c; exact ea.symm.trans ec
  · exact (nd c a hc ha h (by rw [ea,ec,eq])).elim

/-- No one is excluded by the page cap. Thus every maximum matching
uses the same set of authors. -/
theorem same_authors
    (all : ∀ i ∈ b.eligible, b.author i ∈ (reps b s).map b.author)
    {ys : Page} (hy : ys ∈ tier b) :
    ((reps b s).map b.author).Perm (ys.map b.author) := by
  obtain ⟨matchY,big⟩ := (tier_iff _ _).mp hy
  have sub : ys.map b.author ⊆ (reps b s).map b.author := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact all i (matchY.1.1 hi)
  apply (List.perm_ext_iff_of_nodup (reps_match b s).2 matchY.2).mpr
  intro a
  refine ⟨?_,fun h => sub h⟩
  intro ha
  apply Classical.byContradiction
  intro miss
  have le := (List.nodup_cons.mpr ⟨miss,matchY.2⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨ha,sub⟩)
  have := big _ (reps_match b s)
  simp only [List.length_cons,List.length_map] at le
  omega

private theorem cap (xs : Page) (s : Score) : ∃ U : Rat, ∀ i ∈ xs, s i ≤ U := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons i xs ih =>
    obtain ⟨U,hu⟩ := ih
    refine ⟨max (s i) U,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | m
    · grind
    · have := hu j m; grind

private theorem ceiling {xs : Page} {t : Score} {U : Rat} (h : ∀ i ∈ xs, t i ≤ U) :
    totalScore t xs ≤ (xs.length : Rat) * U := by
  induction xs with
  | nil => simp [totalScore]
  | cons i xs ih =>
    have := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    have := h i List.mem_cons_self
    simp [totalScore] at *
    grind

private theorem gain_step {xs : Page} {i : Nat} {t u : Score} {g : Rat}
    (hi : i ∈ xs) (up : ∀ j, t j ≤ u j) (inc : u i = t i + g) :
    totalScore t xs + g ≤ totalScore u xs := by
  have mono (l : Page) : totalScore t l ≤ totalScore u l := by
    induction l with
    | nil => exact Rat.le_refl
    | cons j l ih =>
      have := up j
      simp [totalScore] at *
      grind
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hi
  have := mono l
  have := mono r
  simp [totalScore,List.sum_append] at *
  grind

/-- A non-baseline choice could be maintained while raising the
baseline total by a fixed positive step as often as desired. -/
private theorem climb (policy : Upgrade b f) (nn : NN b s)
    (full : (reps b s).length = b.limit)
    (pop : ∀ p ∈ tier b, ((reps b s).map b.author).Perm (p.map b.author))
    (loss : Unbeaten b s)
    (diff : ¬ (f s).Perm (reps b s)) {g U : Rat} (pos : 0 < g)
    (gap : ∀ i ∈ reps b s, ∀ j ∈ b.eligible, s j < s i →
      ((reps b s).length : Rat) * g < s i - s j)
    (bound : ∀ i ∈ b.eligible, s i ≤ U)
    (n : Nat) :
    ∃ t : Score, (∀ i, s i ≤ t i) ∧ (∀ i, i ∉ reps b s → t i = s i) ∧
      (∀ i ∈ b.eligible, t i ≤ U) ∧ ¬ (f t).Perm (reps b s) ∧
      totalScore s (reps b s) + (n : Rat)*g ≤ totalScore t (reps b s) := by
  induction n with
  | zero => exact ⟨s,fun _ => Rat.le_refl,fun _ _ => rfl,bound,diff,by simp; grind⟩
  | succ n ih =>
    obtain ⟨t,up,off,capT,changed,rise⟩ := ih
    have nonneg : NN b t := fun i h => Rat.le_trans (nn i h) (up i)
    have mem := policy.feasible t nonneg
    have valid := ((tier_iff _ _).mp mem).1
    have keep := anchored up off
    have money := policy.noLoss t nonneg
    rw [select_full (keep.length_eq.trans full),perm_sum _ keep] at money
    have xs := (reps_match b s).2
    have deficit : ∃ i ∈ reps b s, ∃ j ∈ f t, b.author i = b.author j ∧
        ((reps b s).length : Rat) * g < t i - t j := by
      obtain ⟨i,hi,j,hj,eq,lt⟩ := loss _ mem changed
      have ne : j ∉ reps b s := by
        intro h
        have := uniq xs hi h eq
        grind
      have := gap i hi j (valid.1.1 hj) lt
      have := off j ne
      have := up i
      exact ⟨i,hi,j,hj,eq,by grind⟩
    obtain ⟨i,hi,j,hj,eq,more⟩ :=
      winner pos xs valid.2 (pop _ mem) deficit money
    let u : Score := fun k => if k = i then t i + g else t k
    have tu : ∀ k, t k ≤ u k := by intro k; unfold u; grind
    have here : u i = t i + g := by simp [u]
    have nu : NN b u := fun k h => Rat.le_trans (nonneg k h) (tu k)
    refine ⟨u,fun k => Rat.le_trans (up k) (tu k),?_,?_,?_,?_⟩
    · intro k hk
      have ne : k ≠ i := fun e => hk (e ▸ hi)
      simp [u,ne,off k hk]
    · intro k hk
      have := capT j (valid.1.1 hj)
      have := capT k hk
      unfold u
      grind
    · intro h
      obtain ⟨k,hk,ak,high⟩ := policy.protect t u nonneg nu j hj tu
        (by intro k n; unfold u; grind)
      have e := uniq xs hi (h.subset hk) (eq.trans ak.symm)
      grind
    · have := gain_step hi tu here
      rw [Rat.natCast_add]
      grind

/-- If every other set hurts at least one author, no safe pointwise
upgrade can choose a different set, even if display order is free. -/
theorem forced (policy : Upgrade b f) (nn : NN b s)
    (full : (reps b s).length = b.limit)
    (pop : ∀ p ∈ tier b, ((reps b s).map b.author).Perm (p.map b.author))
    (loss : Unbeaten b s) : (f s).Perm (select b s) := by
  rw [select_full full]
  apply Classical.byContradiction
  intro diff
  obtain ⟨g,pos,gap⟩ := exists_step (reps b s) b.eligible s
  obtain ⟨U,bound⟩ := cap b.eligible s
  obtain ⟨n,ex⟩ := exceeds (((reps b s).length : Rat)*U - totalScore s (reps b s)) pos
  obtain ⟨t,_,_,capT,_,rise⟩ := climb policy nn full pop loss diff pos gap bound n
  have h := ceiling (xs := reps b s) (t := t) (U := U)
    (fun i hi => capT i ((reps_match b s).1.1 hi))
  grind

/-- Arbitrary page size and arbitrary author-thread graph. When the page
holds all eligible authors exactly once, changes to the chosen set require
a selected tweet to tie with another eligible tweet by its own author. -/
theorem no_ties (policy : Upgrade b f) (nn : NN b s)
    (full : (reps b s).length = b.limit)
    (all : ∀ i ∈ b.eligible, b.author i ∈ (reps b s).map b.author)
    (strict : ∀ i ∈ reps b s, ∀ j ∈ b.eligible, b.author i = b.author j →
      i ≠ j → s i ≠ s j) :
    (f s).Perm (select b s) := by
  refine forced policy nn full (fun _ h => same_authors all h) ?_
  intro ys h diff
  exact loser h (fun i hi => (same_authors all h).subset (List.mem_map_of_mem hi)) strict diff

end ThreadChoice.Rigid
