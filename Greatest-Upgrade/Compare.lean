import Proof.ThreeSorted
import Proof.Obstruction

/-! Emit both sets of reference answers in the same order as the
space-separated input scores. The original selector handles all raw
tweets together, including inter-block score ties. -/
open ThreadChoice

def encode (l : Page) := String.join (l.map toString)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let numbers := ((row.trimAscii.toString.splitOn " ").map String.toNat!).toArray
    let s : Score := fun i => ((numbers[i]?.getD 0 : Nat) : Rat)
    let pages ← match numbers.size with
      | 7 => pure [select Three.three s, Three.Sorted.feed false s, Three.Sorted.feed true s]
      | 8 => pure [select Four.four s, Four.policy false s, Four.policy true s]
      | _ => throw (IO.userError "Expected seven or eight scores")
    IO.println (String.intercalate " " (pages.map encode))
