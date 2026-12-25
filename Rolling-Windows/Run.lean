import Spacing
open Rolling

def main : IO Unit := do
  IO.println "Cap | maximum move | destinations of posts 36,46,79,83,89 | improved | clean 35 | intervening"
  for b in [0,5,6,9,10,42,43,53,104] do
    let p := choice b
    IO.println s!"{b} | {cost p} | {p.list} | {improved p} | {unique35 p} | {span b - 1}"
