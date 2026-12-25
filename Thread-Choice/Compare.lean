import Proof
open ThreadChoice

/- Deterministic fixtures shared with compare.rs. The score units are
eighths so the input order is exactly representable in both number systems. -/
def fixture (seed : Nat) : IO Unit := do
  let code := fun i => (seed+1)*7919 + 104729*i + 37*i*seed + 11*i*i
  let range := List.range (seed % 7)
  let ids := if seed % 2 = 0 then range else range.reverse
  let b : Batch := ⟨ids,fun i => (code i / 17) % (seed % 5 + 1),
    fun i => (code i / 23) % ((seed/5) % 5 + 1), (seed/7) % 7⟩
  let s : Score := fun i => (((code i / 11) % 7 : Nat) : Rat) / 8
  let ok := fun i => decide ((code i / 29) % 4 ≠ 0)
  let page := run b s ok
  let all := run b s (fun _ => true)
  let fmt := fun (l : List Nat) => String.intercalate "," (l.map toString)
  IO.println (toString seed ++ "|" ++ fmt all ++ "|" ++ fmt page)

def main : IO Unit := do
  for i in [0:4096] do fixture i
