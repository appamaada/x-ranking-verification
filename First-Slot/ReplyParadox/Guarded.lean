import ReplyParadox.Total
import ReplyParadox.Binary64

/-!
# From checked pairs to complete rankings

The input here consists of *final*, already computed scores. A finite binary64
score can be recorded exactly as a rational. No equality between the real
product and the rounded product is assumed. The sum is the mathematical sum
of those recorded values, not the result of a floating-point accumulator.

Each inner list represents one author's posts. `Post.id` is the input
position, used to break ties. Only this ID and `Award.score` matter below.
-/
namespace ReplyParadox.Guarded
open Repair TopK Total

/-- An already computed score. No additional discount applies. -/
def recorded (id : Nat) (score : Rat) : Award := ⟨⟨id, score, 1⟩, 1⟩

@[simp] theorem recorded_score (id : Nat) (s : Rat) : (recorded id s).score = s := by
  simp [recorded, Award.score, Post.adjusted, Rat.mul_one]

/-- At most two entries change. The old leader outranks the unaffected
entries. The new leader moves up and the secondary assignment moves down,
including input order on ties. The pair's exact total cannot decrease. -/
def Change (before after : List Award) : Prop :=
  before.Perm after ∨
  ∃ (p q hi lo : Award) (rest : List Award),
    before.Perm (p :: q :: rest) ∧ after.Perm (hi :: lo :: rest) ∧
    ([p.post.id, q.post.id] : List Nat).Perm [hi.post.id, lo.post.id] ∧
    (∀ a ∈ q :: rest, prior p a) ∧
    prior hi p ∧ prior q lo ∧
    p.score + q.score ≤ hi.score + lo.score

/-- Each author's entries may come in any storage order. The tie-break IDs
stay attached to the entries when moving the checked pair to the front. -/
theorem Change.perm {xs ys us vs : List Award} (h : Change xs ys)
    (hu : us.Perm xs) (hv : vs.Perm ys) : Change us vs := by
  rcases h with same | ⟨p,q,hi,lo,rest,hx,hy,facts⟩
  · exact Or.inl (hu.trans (same.trans hv.symm))
  · exact Or.inr ⟨p,q,hi,lo,rest,hu.trans hx,hv.trans hy,facts⟩

theorem Change.ids {xs ys : List Award} (h : Change xs ys) :
    (xs.map (·.post.id)).Perm (ys.map (·.post.id)) := by
  rcases h with same | ⟨p,q,hi,lo,rest,hx,hy,perm,_⟩
  · exact same.map _
  · exact (hx.map _).trans ((perm.append_right _).trans (hy.map fun (a : Award) => a.post.id).symm)

/-- The best final score for this author cannot fall when switching rules
on the same batch. This comparison alone is not a monotonicity theorem
between different batches. -/
theorem Change.best_le {xs ys : List Award} (h : Change xs ys) :
    best xs ≤ best ys := by
  apply peak_le (peak_nonnegative _)
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  rcases h with same | ⟨p,q,hi,lo,rest,hx,hy,_,lead,up,_⟩
  · exact le_peak (List.mem_map_of_mem (same.mem_iff.mp ha))
  · have high : hi ∈ ys := hy.mem_iff.mpr (by simp)
    have pa : prior p a := by
      rcases List.mem_cons.mp (hx.mem_iff.mp ha) with rfl | other
      · simp [prior]
      · exact lead a other
    have cmp := transitive hi p a up pa
    simp only [prior, decide_eq_true_eq] at cmp
    exact Rat.le_trans (show a.score ≤ hi.score by grind)
      (le_peak (List.mem_map_of_mem high))

theorem Change.counts {xs ys : List Award} (h : Change xs ys)
    {g : Gate} (hg : IsCut g) :
    (0 < xs.countP g → 0 < ys.countP g) ∧ ys.countP g - 1 ≤ xs.countP g - 1 := by
  rcases h with same | ⟨p,q,hi,lo,rest,hx,hy,_,lead,up,down,_⟩
  · rw [same.countP_eq]; simp
  rw [hx.countP_eq, hy.countP_eq]
  have high := hg _ _ up
  have low := hg _ _ down
  by_cases gp : g p
  · simp only [List.countP_cons, gp, high gp, ite_true]
    split <;> split <;> grind
  · have zero : (q :: rest).countP g = 0 := by
      exact List.countP_eq_zero.mpr fun a ha ga => gp (hg p a (lead a ha) ga)
    have gq : ¬g q := fun hq => gp (hg p q (lead q (by simp)) hq)
    have glo : ¬g lo := fun hl => gq (low hl)
    simp only [List.countP_cons, ite_eq_right gp, ite_eq_right gq,
      ite_eq_right glo, Nat.add_zero] at zero ⊢
    split <;> omega

theorem Change.excess {xs ys : List Award} (h : Change xs ys) (t : Rat) :
    above t xs ≤ above t ys := by
  rcases h with same | ⟨p,q,hi,lo,rest,hx,hy,_,lead,up,_,gain⟩
  · rw [above_perm t same]; exact Rat.le_refl
  have pq := lead q (by simp)
  simp only [prior, decide_eq_true_eq] at up pq
  rw [above_perm t hx, above_perm t hy]
  simp only [above]
  grind

/-- Input order only matters on equal scores. In particular, if the new
secondary score ties the old one, the old secondary post must precede the
demoted post. Merely requiring a weak numerical decrease is insufficient. -/
theorem recorded_swap {i j : Nat} {p q hi lo : Rat} {rest : List Award}
    (leader : ∀ a ∈ recorded j q :: rest, prior (recorded i p) a)
    (up : p < hi)
    (down : lo < q ∨ (lo = q ∧ j ≤ i))
    (gain : p + q ≤ hi + lo) :
    Change (recorded i p :: recorded j q :: rest) (recorded j hi :: recorded i lo :: rest) := by
  refine Or.inr ⟨_,_,_,_,_,.refl _,.refl _,.swap _ _ _,leader,?_,?_,?_⟩
  · simp only [prior, decide_eq_true_eq, recorded_score]; exact Or.inl up
  · simp only [prior, decide_eq_true_eq, recorded_score]
    exact down.imp_right fun h => ⟨h.1.symm, h.2⟩
  · simpa only [recorded_score] using gain

/-- The leader keeps its post ID. A weak decrease is sufficient for the
secondary score because the secondary post also keeps its ID. -/
theorem recorded_keep {i j : Nat} {p q hi lo : Rat} {rest : List Award}
    (leader : ∀ a ∈ recorded j q :: rest, prior (recorded i p) a)
    (up : p < hi)
    (down : lo ≤ q)
    (gain : p + q ≤ hi + lo) :
    Change (recorded i p :: recorded j q :: rest) (recorded i hi :: recorded j lo :: rest) := by
  refine Or.inr ⟨_,_,_,_,_,.refl _,.refl _,.refl _,leader,?_,?_,?_⟩
  · simp only [prior, decide_eq_true_eq, recorded_score]; exact Or.inl up
  · simp only [prior, decide_eq_true_eq, recorded_score]
    change lo < q ∨ (q = lo ∧ j ≤ j)
    grind
  · simpa only [recorded_score] using gain

/-- Whichever ID receives the higher score, it becomes this author's
maximum. In particular, if the caller supplied the greatest standalone
score as `hi`, then the new best is exactly that standalone maximum. -/
theorem recorded_best {i j : Nat} {p q hi lo : Rat} {rest : List Award}
    (keep : Bool) (leader : ∀ a ∈ recorded j q :: rest, prior (recorded i p) a)
    (nonnegative : 0 ≤ hi) (up : p < hi) (down : lo ≤ q) :
    best (recorded i (if keep then hi else lo) ::
      recorded j (if keep then lo else hi) :: rest) = hi := by
  have bound : ∀ a ∈ recorded j q :: rest, a.score ≤ hi := by
    intro a ha
    have old := leader a ha
    simp only [prior, decide_eq_true_eq, recorded_score] at old
    grind
  have small := bound (recorded j q) (by simp)
  rw [recorded_score] at small
  apply Rat.le_antisymm
  · apply peak_le nonnegative
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | tail
    · rw [recorded_score]; split <;> grind
    · rw [recorded_score]; split <;> grind
    · exact bound a (List.mem_cons_of_mem _ tail)
  · apply le_peak
    cases keep <;> simp [recorded_score]

open Binary64

/-- Connect the check on ordered binary64 encodings to a ranking change
on exact score values, in units of the smallest subnormal. The decrease
is strict to prevent a tie from gaining priority by changing post ID. -/
theorem guarded_pair {i j low old high down : Nat} {rest : List Award}
    (keep : Bool) (positive : 0 < low) (order : low ≤ old) (up : old < high)
    (decrease : down < low) (cost : low - down ≤ allowance low old high)
    (leader : ∀ a ∈ recorded j (units low) :: rest, prior (recorded i (units old)) a) :
    Change (recorded i (units old) :: recorded j (units low) :: rest)
      (recorded i (units (if keep then high else down)) ::
       recorded j (units (if keep then down else high)) :: rest) ∧
    best (recorded i (units (if keep then high else down)) ::
          recorded j (units (if keep then down else high)) :: rest) = (units high : Rat) := by
  have taller : (units old : Rat) < units high := by
    rw [Rat.natCast_lt_natCast]; exact units_lt up
  have shorter : (units down : Rat) < units low := by
    rw [Rat.natCast_lt_natCast]; exact units_lt decrease
  have nonneg : 0 ≤ (units high : Rat) := by
    have more := units_lt (Nat.lt_trans (Nat.lt_of_lt_of_le positive order) up)
    exact Rat.le_trans Rat.natCast_nonneg (Rat.le_of_lt (Rat.natCast_lt_natCast.mpr more))
  have gain := pair_sum_allowance_rat (Nat.le_of_lt decrease) order (Nat.le_of_lt up) cost
  rw [Rat.add_comm (units low : Rat), Rat.add_comm (units down : Rat)] at gain
  have highest := recorded_best keep leader nonneg taller (Rat.le_of_lt shorter)
  constructor
  · cases keep
    · exact (recorded_swap leader taller (Or.inl shorter) gain).perm (.refl _) (.swap _ _ _)
    · exact recorded_keep leader taller (Rat.le_of_lt shorter) gain
  · cases keep <;> exact highest

def Safe (old new : Rule) (ps : Feed) := ∀ xs ∈ ps, Change (old xs) (new xs)

theorem Safe.ids {old new : Rule} {ps : Feed} (safe : Safe old new ps) :
    ((pool old ps).map (·.post.id)).Perm ((pool new ps).map (·.post.id)) := by
  induction ps with
  | nil => exact .refl _
  | cons xs ps ih =>
    have step := (safe xs (by simp)).ids
    have tail := ih fun ys hy => safe ys (List.mem_cons_of_mem _ hy)
    simp only [pool, List.map_cons, List.flatten_cons, List.map_append] at tail ⊢
    exact step.append tail

theorem Safe.excess {old new : Rule} {ps : Feed} (safe : Safe old new ps) (t : Rat) :
    above t (pool old ps) ≤ above t (pool new ps) := by
  induction ps with
  | nil => exact Rat.le_refl
  | cons xs ps ih =>
    have step := (safe xs (by simp)).excess t
    have tail := ih fun ys hy => safe ys (List.mem_cons_of_mem _ hy)
    simp only [pool, List.map_cons, List.flatten_cons, above_append] at tail ⊢
    grind

/-- Taking the k-th score of the new list as threshold makes its
excess bound exact. This does not require the lists to have the same order. -/
theorem sum_compare (xs ys : List Award) (size : xs.length = ys.length)
    (sorted : ys.Pairwise (fun a b => prior a b = true))
    (excess : ∀ t, above t xs ≤ above t ys) (k : Nat) :
    sum (xs.take k) ≤ sum (ys.take k) := by
  have ordered : ∀ {x y : Award}, prior x y = true → y.score ≤ x.score := by
    intro x y h
    simp only [prior, decide_eq_true_eq] at h
    grind
  have takes : (xs.take k).length = (ys.take k).length := by simp only [List.length_take, size]
  rcases List.eq_nil_or_concat (ys.take k) with none | ⟨front, last, some⟩
  · rw [none, List.length_nil] at takes
    rw [none, List.eq_nil_of_length_eq_zero takes]
    exact Rat.le_refl
  · let t := last.score
    have whole := List.take_append_drop k ys
    rw [← whole, List.pairwise_append] at sorted
    have high : ∀ x ∈ ys.take k, t ≤ x.score := by
      intro x hx
      have p := sorted.1
      rw [some, List.concat_eq_append, List.pairwise_append] at p
      rw [some, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ordered (p.2.2 x hx last (by simp))
      · exact Rat.le_refl
    have low : ∀ y ∈ ys.drop k, y.score ≤ t := fun y hy =>
      ordered (sorted.2.2 last (by rw [some]; simp) y hy)
    have exact_new : sum (ys.take k) = ((ys.take k).length : Rat) * t + above t ys := by
      rw [sum_eq t high]
      conv => rhs; rw [← whole, above_append, above_zero t low]
      grind
    have bound_old : sum (xs.take k) ≤ ((xs.take k).length : Rat) * t + above t xs := by
      have s := sum_le t (xs.take k)
      have split := above_append t (xs.take k) (xs.drop k)
      rw [List.take_append_drop] at split
      have rest := above_nonneg t (xs.drop k)
      grind
    have bound := excess t
    rw [exact_new, ← takes]
    grind

/-- For any finite feed, one checked pair per changed author suffices.
Compare both rankings on identical inputs, before subsequent filtering. -/
theorem every_cutoff {old new : Rule} {ps : Feed} (safe : Safe old new ps)
    (input : unique (pool old ps)) (k : Nat) :
    distinct old ps k ≤ distinct new ps k ∧ Total.total old ps k ≤ Total.total new ps k := by
  have len := safe.ids.length_eq
  simp only [List.length_map] at len
  constructor
  · exact compare_at_k (fun xs hx _ hg => (safe xs hx).counts hg)
      input (safe.ids.nodup_iff.mp input) len k
  · apply sum_compare _ _ _ (List.pairwise_mergeSort transitive TopK.total _) _ k
    · simp only [List.length_mergeSort, len]
    · intro t
      rw [above_perm t (List.mergeSort_perm _ _), above_perm t (List.mergeSort_perm _ _)]
      exact safe.excess t

end ReplyParadox.Guarded
