import Proof.Pipeline

/-!
Request size and latency can be traded without changing the ideal result.
After the first denial, recompute. If some replacement still needs a
decision, decide the whole residual pool at once. The proof uses fixed
verdicts. The adapter caches earlier approvals and validates responses.
-/
namespace ThreadChoice

def twoBatches (b : Batch) (s : Score) (ok : Nat → Bool) : Page :=
  if rejects b s ok = [] then select b s
  else
    let c := again b s ok
    let approved := (select b s).filter ok
    if (select c s).all (fun i => decide (i ∈ approved)) then select c s
    else select (restrict c ok) s

theorem two_eq (b : Batch) (s : Score) (ok : Nat → Bool) :
    twoBatches b s ok = run b s ok := by
  rw [run_eq,twoBatches]
  split
  · rename_i h
    exact (restrict_page _ _ _ (by simpa [rejects,List.filter_eq_nil_iff] using h)).symm
  · dsimp only
    split
    · rename_i known
      have keep : ∀ i ∈ select (again b s ok) s, ok i := by
        intro i hi
        have h : i ∈ (select b s).filter ok :=
          of_decide_eq_true (List.all_eq_true.mp known _ hi)
        exact (List.mem_filter.mp h).2
      rw [← restrict_page _ _ _ keep,same_allowed]
    · rw [same_allowed]

end ThreadChoice
