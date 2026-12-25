import Proof.Choices
import Proof.Monotone

/-!
A representative is stronger than any alternative from the same author
in a thread unused by the matching. This turns the guarantee on a
representative's score into a guarantee on the best returned score, even
if the matching is followed by extra posts.
-/

namespace ThreadChoice
open Monotone

theorem ahead_of_unused {b : Batch} {s : Score} {xs : Page}
    (good : xs ∈ tier b) (opt : ∀ ys ∈ tier b, Better s xs ys)
    {x y : Nat} (hx : x ∈ xs) (hy : y ∈ b.eligible)
    (unused : b.thread y ∉ xs.map b.thread) (same : b.author x = b.author y) :
    ahead s x y := by
  have outside : y ∉ xs := fun h => unused (List.mem_map_of_mem h)
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨⟨⟨sub,limit,threads⟩,authors⟩,largest⟩ := (tier_iff _ _).mp good
  let alt := pre ++ y :: post
  have eq : alt.length = (pre ++ x :: post).length := by simp [alt]
  have ok : alt ∈ tier b := by
    apply (tier_iff _ _).mpr
    refine ⟨⟨⟨?_, eq.symm ▸ limit, ?_⟩, ?_⟩, fun zs hz => eq.symm ▸ largest zs hz⟩
    · intro z hz
      rcases List.mem_append.mp hz with p | r
      · exact sub (List.mem_append_left _ p)
      rcases List.mem_cons.mp r with rfl | r
      · exact hy
      · exact sub (by simp [r])
    · simp only [alt,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons,
        List.mem_cons,List.mem_append] at threads unused ⊢
      grind
    · simpa only [alt,List.map_append,List.map_cons,same] using authors
  obtain ⟨z,hz,missing,earlier⟩ := opt alt ok y (by simp [alt]) outside
  have ex : z = x := by
    simp only [alt,List.mem_append,List.mem_cons] at hz missing
    grind
  exact ex ▸ earlier

end ThreadChoice
