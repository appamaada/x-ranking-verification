import Examples
open Pareto

def traceCase (pool : Page) (name : String) : IO Unit := do
  let x := baseline pool 35
  let menu := pages pool x.length
  IO.println s!"{name} / {menu.length} possible ordered pages"
  IO.println s!"X model IDs {x.map Tweet.id}"
  for (label,g) in [("Pareto", plain),("All six with position protection",strong),
                      ("All six with frozen ranks",tied pool)] do
    let winners := menu.filter (fun y => decide (beats g pool x y))
    let selected := exactRepair g pool x
    let quick := fast g pool x
    if winners.isEmpty != (selected == x) then throw (IO.userError "incomplete search")
    if !(decide (safe x selected) && decide (safe x quick)) then
      throw (IO.userError "failed safety check")
    IO.println s!"{label} / {winners.length} passing / exhaustive {selected.map Tweet.id} / fast {quick.map Tweet.id}"
  IO.println s!"Standalone {total x} → {total (fast strong pool x)}"
  IO.println s!"Displayed value {utility x} → {utility (fast strong pool x)}"

def main : IO Unit := do
  traceCase seven "Seven tweets"
  traceCase ten "Ten tweets"
