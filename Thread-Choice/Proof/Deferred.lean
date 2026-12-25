import Proof.Contraction

/-!
Validate only the provisional winners. Decisions here come from a fixed,
deterministic per-ID eligibility predicate. Real unresolved requests must
abort without a page. No provisional tweet is shown before validation.
-/
namespace ThreadChoice
open Monotone

def restrict (b : Batch) (p : Nat → Bool) : Batch :=
  {b with eligible := b.eligible.filter p}

theorem ranked_filter (s : Score) (xs : Page) (p : Nat → Bool) :
    ranked s (xs.filter p) = (ranked s xs).filter p := by
  apply List.Perm.eq_of_pairwise _ (ranked_order s _) ((ranked_order s xs).filter p)
  · exact (ranked_perm s _).trans ((ranked_perm s xs).filter p).symm
  · intro x y _ _ xy yx
    unfold ahead at xy yx
    grind

theorem commute (xs : Page) (p q : Nat → Bool) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  rw [List.filter_filter,List.filter_filter]
  exact List.filter_congr (fun _ _ => Bool.and_comm _ _)

/-- Removing a whole thread commutes with taking one per thread. -/
theorem remove_key (key : Nat → Nat) (k : Nat) (xs : Page) :
    firsts key (xs.filter fun y => decide (key y ≠ k)) =
    (firsts key xs).filter fun y => decide (key y ≠ k) := by
  induction xs with
  | nil => simp [firsts]
  | cons x xs ih =>
    simp at ih
    by_cases eq : key x = k
    · simp [eq,firsts,ih,List.filter_filter]
    · simp [eq,firsts,ih]
      exact List.filter_congr (fun _ _ => Bool.and_comm _ _)

theorem keep_take (key : Nat → Nat) (p : Nat → Bool) (n : Nat) (xs : Page)
    (keep : ∀ i ∈ (firsts key xs).take n, p i) :
    (firsts key (xs.filter p)).take n = (firsts key xs).take n := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [firsts,List.take_succ_cons,← remove_key] at keep ⊢
      have yes := keep x (by simp)
      rw [List.filter_cons_of_pos yes, firsts, List.take_succ_cons,← remove_key,commute]
      exact congrArg (List.cons x) (ih _ (fun i hi => keep i (List.mem_cons_of_mem _ hi)))

/-- Removing any rejected candidates leaves the entire order unchanged
when they are absent from this provisional page, including its extras. -/
theorem restrict_page (b : Batch) (s : Score) (p : Nat → Bool)
    (ok : ∀ i ∈ select b s, p i) : select (restrict b p) s = select b s := by
  have r : reps (restrict b p) s = reps b s := by
    apply reps_restrict List.filter_sublist.subset
    intro x hx
    exact List.mem_filter.mpr ⟨(reps_match b s).1.1 hx,ok _ (List.mem_append_left _ hx)⟩
  have rest : unused (restrict b p) s = (unused b s).filter p := by
    unfold unused
    rw [r]
    simp only [restrict,ranked_filter]
    rw [commute]; rfl
  unfold select extra remaining
  rw [r,rest]
  exact congrArg (List.append (reps b s)) (keep_take _ p _ _ (fun i hi =>
    ok i (List.mem_append_right _ hi)))

/-- One step eliminates only negatives among the current winners. -/
def rejects (b : Batch) (s : Score) (ok : Nat → Bool) :=
  (select b s).filter (fun x => !(ok x))

def again (b : Batch) (s : Score) (ok : Nat → Bool) :=
  restrict b (fun x => decide (x ∉ rejects b s ok))

theorem same_allowed (b : Batch) (s : Score) (ok : Nat → Bool) :
    restrict (again b s ok) ok = restrict b ok := by
  unfold again restrict
  simp only [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro i _
  cases h : ok i <;> simp [h,rejects]

theorem progress {b : Batch} {s : Score} {ok : Nat → Bool}
    (h : rejects b s ok ≠ []) : (again b s ok).eligible.length < b.eligible.length := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
  have inpool := (valid b s).1 (List.mem_filter.mp hx).1
  have sub : (again b s ok).eligible.Sublist b.eligible := List.filter_sublist
  by_cases ne : (again b s ok).eligible.length < b.eligible.length
  · exact ne
  · have eq := sub.eq_of_length_le (by omega)
    have mem : x ∈ (again b s ok).eligible := by rw [eq]; exact inpool
    exact ((of_decide_eq_true (List.mem_filter.mp mem).2) hx).elim

/-- Zero fuel fails closed. One plus the pool size always suffices for
a total, fixed predicate. The executable Rust version also caches approvals. -/
def validate (s : Score) (ok : Nat → Bool) : Nat → Batch → Option Page
  | 0, _ => none
  | n+1, b => if rejects b s ok = [] then some (select b s)
    else validate s ok n (again b s ok)

theorem validated_eq (s : Score) (ok : Nat → Bool) (fuel : Nat) (b : Batch)
    (enough : b.eligible.length < fuel) :
    validate s ok fuel b = some (select (restrict b ok) s) := by
  induction fuel generalizing b with
  | zero => omega
  | succ fuel ih =>
    rw [validate]
    split
    · rename_i h
      have ready : ∀ i ∈ select b s, ok i := by
        simpa [rejects,List.filter_eq_nil_iff] using h
      rw [restrict_page b s ok ready]
    · rename_i h
      have := progress h
      rw [ih _ (by omega),same_allowed]

end ThreadChoice
