import Proof.Guarantees
import Proof.Deferred

/-!
For a fixed candidate pool, consume standalone scores, choose a page,
validate provisional winners and refill until all winners pass. Recheck
eligibility, enforce thread uniqueness and cap. The last three operations
are identities on the validated output. No later reordering is assumed.
-/
namespace ThreadChoice

theorem firsts_id {key : Nat → Nat} {xs : Page} (uniq : (xs.map key).Nodup) :
    firsts key xs = xs := by
  apply (firsts_sub key xs).eq_of_length_le
  simpa only [List.length_map] using uniq.length_le_of_subset (firsts_cover key xs)

/-- For already unique threads, keeping the first occurrence and keeping
the highest scorer per thread both preserve every element and its position. -/
def finish (b : Batch) (ok : Nat → Bool) (xs : Page) :=
  (firsts b.thread (xs.filter ok)).take b.limit

def run (b : Batch) (s : Score) (ok : Nat → Bool) :=
  ((validate s ok (b.eligible.length+1) b).map (finish b ok)).getD []

theorem run_eq (b : Batch) (s : Score) (ok : Nat → Bool) :
    run b s ok = select (restrict b ok) s := by
  let c := restrict b ok
  have v := valid c s
  have keep : (select c s).filter ok = select c s := by
    exact List.filter_eq_self.mpr fun _ h => (List.mem_filter.mp (v.1 h)).2
  rw [run,validated_eq _ _ _ _ (by omega)]
  change ((firsts c.thread ((select c s).filter ok)).take c.limit) = _
  rw [keep,firsts_id v.2.2,List.take_of_length_le v.2.1]

/-- Every returned tweet passes eligibility, at most one comes from a
thread, and no competing valid page can be longer or have more authors
at *any* cutoff. -/
theorem coverage (b : Batch) (s : Score) (ok : Nat → Bool) :
    Valid (restrict b ok) (run b s ok) ∧
    ∀ other, Valid (restrict b ok) other →
      other.length ≤ (run b s ok).length ∧
      ∀ k, distinct b other k ≤ distinct b (run b s ok) k := by
  rw [run_eq]
  exact ⟨valid _ _,fun xs h => ⟨fill _ _ _ h, every_prefix _ _ _ h⟩⟩

/-- All other scores stay fixed. For an author already on the page,
their first returned rank cannot worsen and their best returned standalone
score cannot fall. The representative attaining the maximum may change. -/
theorem monotone (b : Batch) (ok : Nat → Bool) (s t : Score) (a : Nat)
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, b.author i ≠ a → t i = s i)
    (was : a ∈ (run b s ok).map b.author) :
    a ∈ (run b t ok).map b.author ∧
    1 + ((run b t ok).map b.author).idxOf a ≤ 1 + ((run b s ok).map b.author).idxOf a ∧
    ∃ y ∈ run b t ok, b.author y = a ∧
      (∀ z ∈ run b t ok, b.author z = a → t z ≤ t y) ∧
      (∀ z ∈ run b s ok, b.author z = a → s z ≤ t y) := by
  rw [run_eq] at was
  rw [run_eq, run_eq]
  exact improves (restrict b ok) _ _ _ inc fixed was

theorem prefix_preserved (b : Batch) (ok : Nat → Bool) (s t : Score) (a k : Nat)
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, b.author i ≠ a → t i = s i)
    (was : a ∈ ((run b s ok).take k).map b.author) :
    a ∈ ((run b t ok).take k).map b.author := by
  rw [run_eq] at was ⊢
  exact stays_in_prefix (restrict b ok) _ _ _ _ inc fixed was

end ThreadChoice
