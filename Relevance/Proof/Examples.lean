import Proof.Pipeline

/-! Tiny exact examples. A smaller ID wins a tie. The examples below
use the kernel evaluator, independently from the Rust replays. -/
namespace ThreadChoice.Examples

def countBatch (n : Nat) : Batch :=
  ⟨[0,1,2], (fun i => if i = 2 then 1 else 0),
    (fun i => if i = 0 then 0 else 1), n⟩

def countScore : Score := fun i =>
  if i = 0 then 27/4 else if i = 1 then 8 else 21/4

/-- Sacha's separate reply (0) and Ada's reply (2) cover both authors.
Sacha's 8-point original (1) would displace Ada. -/
theorem count_pair :
    run (countBatch 2) countScore (fun _ => true) = [0,2] ∧
    run (countBatch 1) countScore (fun _ => true) = [1] ∧
    run (countBatch 2) countScore (fun i => i != 2) = [1,0] := by
  decide +kernel

/-- No one-per-thread feed containing the 8 can include Ada in this batch,
even if scores are ignored. -/
theorem tradeoff (xs : Page) (h : Valid (countBatch 2) xs) (top : 1 ∈ xs) :
    2 ∉ xs := by
  intro ada
  have unique := h.2.2
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem] at unique
  obtain ⟨i,hi,one⟩ := List.mem_iff_getElem.mp top
  obtain ⟨j,hj,two⟩ := List.mem_iff_getElem.mp ada
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := unique i j hi hj lt; rw [one,two] at this; exact this rfl
  · subst j; omega
  · have := unique j i hj hi gt; rw [one,two] at this; exact this rfl

def rankBatch : Batch :=
  ⟨[0,1,2,3], (fun i => if i = 3 then 1 else i),
    (fun i => if i = 3 then 0 else i), 3⟩

def rankScore (reply : Rat) : Score :=
  fun i => if i = 3 then reply * (3/4) else if i = 0 then 9 else if i = 1 then 8 else 7

/-- Ada, Sacha, Bob. Ada remains the selected author in the shared thread.
An even stronger reply still cannot replace her without losing coverage. -/
theorem rank_pair :
    run rankBatch (rankScore 10) (fun _ => true) = [0,1,2] ∧
    run rankBatch (rankScore 11) (fun _ => true) = [0,1,2] ∧
    run rankBatch (rankScore 13) (fun _ => true) = [0,1,2] := by
  decide +kernel

end ThreadChoice.Examples
