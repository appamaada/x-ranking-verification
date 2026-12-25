import Proof.BestPair

namespace ThreadChoice.Four
open Pointwise Monotone

/-- Two disjoint two-by-two blocks. The four authors are numbered 0 to 3
and the four threads are numbered 0 to 3. IDs group both tweets of each
author together. Every tweet is eligible and the page holds four tweets. -/
def four : Batch :=
  ⟨[0,1,2,3,4,5,6,7], fun i => i / 2, fun i => i / 4 * 2 + i % 2, 4⟩

def right (s : Score) : Score := fun i => s (i+4)

def ordered (s : Score) (p : Nat → Nat) := ranked s ((List.range 4).map p)

end ThreadChoice.Four
