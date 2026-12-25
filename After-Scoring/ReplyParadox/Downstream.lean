import ReplyParadox.General

/-!
Two exact families of failures for the scoring → conversation filter
composition. All examples have strict scores within each conversation.
The retained set below models a single winner per conversation, before
any expansion of the selected tweet to a thread. We return scores in
the order of the input groups and compute ranks by counting higher scores.
-/
namespace ReplyParadox.Downstream
open Repair TopK General

/-- On distinct scores, a tweet survives precisely when there is no
strictly better candidate with the same conversation key. -/
def keep (key : Nat → Nat) (xs : List Award) : List Award :=
  xs.filter fun a => !(xs.any fun b =>
    key b.post.id == key a.post.id && decide (a.score < b.score))

def returned (key : Nat → Nat) (f : Rule) (ps : Feed) :=
  (keep key (pool f ps)).map fun a => (a.post.id, a.score)

/-- In both examples, candidate 0 is Sacha's reply and 1 his original.
The reply has base t/w and therefore a standalone score t. -/
def mine (w t : Rat) : List Post := [⟨0,t/w,w⟩, ⟨1,1,1⟩]

private theorem pair {d : Schedule} {w t : Rat} (h0 : d 0 = 1)
    (hw : 0 < w) (lt : w < t) (below : t < 1) :
    old d (mine w t) = [⟨⟨0,t/w,w⟩,1⟩,⟨⟨1,1,1⟩,d 1⟩] ∧
    new d (mine w t) = [⟨⟨1,1,1⟩,1⟩,⟨⟨0,t/w,w⟩,d 1⟩] := by
  have ht := (Rat.lt_div_iff hw).mpr (show 1 * w < t by rw [Rat.one_mul]; exact lt)
  have he : t / w * w = t := Rat.div_mul_cancel (by grind)
  simp [new,old,mine,ordered_pair,Rat.le_of_lt ht,Swap.exchange,Swap.winner,
    slots,List.zipIdx_cons,h0,Post.adjusted,he,below,List.replace]

private theorem raised {d : Schedule} {w : Rat} (h0 : d 0 = 1)
    (hw : 0 < w) (cap : w < 1) :
    new d (mine w 2) = [⟨⟨0,2/w,w⟩,1⟩,⟨⟨1,1,1⟩,d 1⟩] := by
  have ht := (Rat.lt_div_iff hw).mpr (show 1 * w < 2 by rw [Rat.one_mul]; grind)
  have he : 2 / w * w = 2 := Rat.div_mul_cancel (by grind)
  simp [new,mine,ordered_pair,Rat.le_of_lt ht,Swap.exchange,Swap.winner,
    slots,List.zipIdx_cons,h0,Post.adjusted,he,show ¬(2:Rat) < 1 by decide +kernel]

private theorem single {d : Schedule} (h0 : d 0 = 1) (p : Post) :
    old d [p] = [⟨p,1⟩] ∧ new d [p] = [⟨p,1⟩] := by
  simp [old,new,ordered,Swap.exchange,Swap.winner,slots,List.zipIdx_cons,h0]

/-- Sacha's original and Ada's reply share a conversation. -/
def countKey (id : Nat) := if id = 0 then 0 else 1

/-- For *every* genuine reply discount and second-slot discount,
two returned authors can become one. Only the first two slots matter. -/
theorem count_failure {d : Schedule} {w : Rat} (h0 : d 0 = 1)
    (hd : 0 ≤ d 1) (disc : d 1 < 1) (hw : 0 < w) (cap : w < 1) :
    ∃ r a : Rat, w < r ∧ r < 1 ∧ 0 < a ∧ d 1 < a ∧ a < r ∧
      let ps := [mine w r, [⟨2,a/w,w⟩]]
      returned countKey (old d) ps = [(0,r),(2,a)] ∧
      returned countKey (new d) ps = [(1,1),(0,r * d 1)] := by
  let r := (1 + max (d 1) w)/2
  have wr : w < r := by unfold r; rw [Rat.max_def]; split <;> grind
  have dr : d 1 < r := by unfold r; rw [Rat.max_def]; split <;> grind
  have small : r < 1 := by unfold r; rw [Rat.max_def]; split <;> grind
  let a := (d 1 + r)/2
  have da : d 1 < a := by unfold a; grind
  have ar : a < r := by unfold a; grind
  have ea : a / w * w = a := Rat.div_mul_cancel (by grind)
  have er : r / w * w = r := Rat.div_mul_cancel (by grind)
  have data := pair h0 hw wr small
  refine ⟨r,a,wr,small,by grind,da,ar,?_⟩
  simp [returned, pool, data.1, data.2, (single h0 _).1, (single h0 _).2,
    keep, countKey, Award.score, Post.adjusted, ea, er, da, show ¬ a < d 1 by grind,
    show a < 1 by grind, show ¬ 1 < a by grind]

/-- Only Sacha's reply and Ada's root share a conversation. -/
def rankKey (id : Nat) := if id = 0 then 2 else id

def place (xs : List (Nat × Rat)) (score : Rat) :=
  1 + xs.countP (fun x => decide (score < x.2))

/-- The non-reply tweets stay fixed. Sacha's reply improves to a
standalone 2 but still loses to Ada's 3. Sacha's only survivor falls
from second to third, for all genuine reply and second-slot discounts. -/
theorem rank_failure {d : Schedule} {w : Rat} (h0 : d 0 = 1)
    (hd : 0 ≤ d 1) (disc : d 1 < 1) (hw : 0 < w) (cap : w < 1) :
    ∃ r b : Rat, w < r ∧ r < 1 ∧ r / w < 2 / w ∧ d 1 < b ∧ b < 1 ∧
      let run := fun t => returned rankKey (new d)
        [mine w t, [⟨2,3,1⟩], [⟨3,b,1⟩]]
      run r = [(1,1),(2,3),(3,b)] ∧ run 2 = [(1,d 1),(2,3),(3,b)] ∧
      place (run r) 1 = 2 ∧ place (run 2) (d 1) = 3 := by
  let r := (1+w)/2
  let b := (1+d 1)/2
  have wr : w < r := by unfold r; grind
  have small : r < 1 := by unfold r; grind
  have db : d 1 < b := by unfold b; grind
  have b1 : b < 1 := by unfold b; grind
  have er : r / w * w = r := Rat.div_mul_cancel (by grind)
  have et : 2 / w * w = 2 := Rat.div_mul_cancel (by grind)
  have increase : r / w < 2 / w := (Rat.lt_div_iff hw).mpr (by rw [er]; grind)
  have data := pair h0 hw wr small
  have step := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt small) hd
  rw [Rat.one_mul] at step
  have s3 : r * d 1 < 3 := by grind
  refine ⟨r,b,wr,small,increase,db,b1,?_⟩
  let run := fun t => returned rankKey (new d)
    [mine w t, [⟨2,3,1⟩], [⟨3,b,1⟩]]
  have first : run r = [(1,1),(2,3),(3,b)] := by
    simp [run, returned, pool, data.2, (single h0 _).2, keep, rankKey,
      Award.score, Post.adjusted, er, s3, show ¬ 3 < r * d 1 by grind]
  have last : run 2 = [(1,d 1),(2,3),(3,b)] := by
    simp [run, returned, pool, raised h0 hw cap, (single h0 _).2, keep, rankKey,
      Award.score, Post.adjusted, et, show (2:Rat) < 3 by decide +kernel,
      show ¬ (3:Rat) < 2 by decide +kernel]
  refine ⟨first,last,?_,?_⟩
  · change place (run r) 1 = 2
    rw [first]
    simp [place,show (1:Rat) < 3 by decide +kernel,show ¬1 < b by grind]
  · change place (run 2) (d 1) = 3
    rw [last]
    simp [place,show d 1 < 3 by grind,db]

end ReplyParadox.Downstream
