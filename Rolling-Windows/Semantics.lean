import Reduction
import Windows

/-!
Direct specification of window statistics. The input is the 105-post row
model, with the original post index used as its unique ID. Count each
author's original posts whose new positions fall inside (i,j]. No compressed
search or special cases appear in the direct specification.
-/
namespace Semantics
open Reduction Rolling

def posts : List Nat := List.range' 1 105

def authors : List Nat := (posts.map author).eraseDups

def byAuthor (k : Nat) : List Nat := posts.filter (fun x => decide (author x = k))

def inside (i j x : Nat) : Bool := decide (i < x ∧ x ≤ j)

def frequency (f : Nat → Nat) (i j k : Nat) : Nat :=
  (byAuthor k).countP (fun x => inside i j (f x))

/-- Each author contributes to the number represented, the largest count
and the sum of squared counts. -/
def tally : List Nat → Profile
  | [] => ⟨0, 0, 0⟩
  | n :: ns =>
    let t := tally ns
    ⟨present n + t.distinct, max n t.peak, n*n + t.squares⟩

def direct (f : Nat → Nat) (i j : Nat) : Profile :=
  tally (authors.map (frequency f i j))

/- Verify the fixed sample partition directly in the Lean kernel. -/
def uniquePosts : List Nat := posts.filter (fun x => decide (x ∉ marked))

theorem partition_posts : posts.Perm (marked ++ uniquePosts) := by decide +kernel

theorem partition_authors : authors.Perm (1 :: 26 :: 34 :: 35 :: uniquePosts) := by
  decide +kernel

theorem unique_author {k : Nat} (hk : k ∈ uniquePosts) : byAuthor k = [k] := by
  have all : uniquePosts.all (fun a => byAuthor a == [a]) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp all k hk)

theorem tally_perm {xs ys : List Nat} (h : xs.Perm ys) : tally xs = tally ys := by
  induction h with
  | nil => rfl
  | cons n _ ih => simp only [tally, ih]
  | swap x y xs => simp only [tally, Nat.add_left_comm, Nat.max_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem frequency_unique {f : Nat → Nat} (h : Admissible f) (i j : Nat)
    {k : Nat} (hk : k ∈ uniquePosts) : frequency f i j k = hit i j k := by
  have mf : k ∈ posts := (List.mem_filter.mp hk).1
  obtain ⟨m, hm, eq⟩ := List.mem_range'.mp mf
  have excl : k ∉ marked := of_decide_eq_true (List.mem_filter.mp hk).2
  have no : k ∉ slots := by simp [slots, marked] at *; omega
  unfold frequency
  rw [unique_author hk, List.countP_singleton, fixed h (by omega) (by omega) no]
  simp [inside, hit]

theorem tally_unique {f : Nat → Nat} (h : Admissible f) (i j : Nat)
    {ks : List Nat} (hk : ks ⊆ uniquePosts) :
    tally (ks.map (frequency f i j)) =
      let s := ks.countP (inside i j)
      (⟨s, present s, s⟩ : Profile) := by
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∈ uniquePosts := hk (List.mem_cons.mpr (.inl rfl))
    have sub : xs ⊆ uniquePosts := fun _ hmem => hk (List.mem_cons.mpr (.inr hmem))
    simp only [List.map_cons, tally, frequency_unique h i j hx, ih sub, List.countP_cons,
      hit, inside, decide_eq_true_eq]
    by_cases hw : i < x ∧ x ≤ j
    · simp [hw, present, Nat.add_comm]
      split <;> decide
    · simp [hw, present]

theorem count_interval (i j : Nat) (hij : i < j) (hj : j ≤ 105) :
    posts.countP (inside i j) = j - i := by
  have splitPosts : posts = (List.range' 1 i ++ List.range' (1 + i) (j - i)) ++
      List.range' (1 + j) (105 - j) := by
    rw [List.range'_append_1, show i + (j-i) = j by omega,
      List.range'_append_1, show j + (105-j) = 105 by omega]
    rfl
  have left : (List.range' 1 i).countP (inside i j) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨m, hm, eq⟩ := List.mem_range'.mp ha
    simp [inside]
    omega
  have right : (List.range' (1+j) (105-j)).countP (inside i j) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨m, hm, eq⟩ := List.mem_range'.mp ha
    simp [inside]
    omega
  have mid : (List.range' (1+i) (j-i)).countP (inside i j) = j-i := by
    apply (List.countP_eq_length.mpr ?_).trans List.length_range'
    intro a ha
    obtain ⟨m, hm, eq⟩ := List.mem_range'.mp ha
    simp [inside]
    omega
  rw [splitPosts, List.countP_append, List.countP_append, left, mid, right]
  omega

theorem count_unique (i j : Nat) (hij : i < j) (hj : j ≤ 105) :
    uniquePosts.countP (inside i j) = singletons i j := by
  have t := partition_posts.countP_eq (inside i j)
  rw [count_interval i j hij hj, List.countP_append] at t
  change _ = j - i - marked.countP (inside i j)
  omega

theorem frequency_four {f : Nat → Nat} (h : Admissible f) (i j : Nat) :
    frequency f i j 1 = hit i j 1 + hit i j (f 46) + hit i j (f 83) ∧
    frequency f i j 26 = hit i j 26 + hit i j (f 89) ∧
    frequency f i j 34 = hit i j 34 + hit i j (f 36) ∧
    frequency f i j 35 = hit i j 35 + hit i j (f 79) := by
  have h₁ : byAuthor 1 = [1, 46, 83] := by decide +kernel
  have h₂ : byAuthor 26 = [26, 89] := by decide +kernel
  have h₃ : byAuthor 34 = [34, 36] := by decide +kernel
  have h₄ : byAuthor 35 = [35, 79] := by decide +kernel
  have e₁ : f 1 = 1 := fixed h (by decide) (by decide) (by decide)
  have e₂ : f 26 = 26 := fixed h (by decide) (by decide) (by decide)
  have e₃ : f 34 = 34 := fixed h (by decide) (by decide) (by decide)
  have e₄ : f 35 = 35 := fixed h (by decide) (by decide) (by decide)
  simp only [frequency, h₁, h₂, h₃, h₄, List.countP_cons, List.countP_nil, inside, hit,
    decide_eq_true_eq, e₁, e₂, e₃, e₄]
  omega

/-- The reduced window evaluator returns the actual frequency statistics
for every interval and every admissible original-to-destination permutation. -/
theorem window_eq_direct {f : Nat → Nat} (h : Admissible f) {i j : Nat}
    (hij : i < j) (hj : j ≤ 105) :
    window ⟨f 36, f 46, f 79, f 83, f 89⟩ i j = direct f i j := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := frequency_four h i j
  unfold direct
  rw [tally_perm (partition_authors.map (frequency f i j))]
  have ts := tally_unique h i j (List.Subset.refl uniquePosts)
  simp only [List.map_cons, tally, ts, count_unique i j hij hj, h₁, h₂, h₃, h₄,
    window, core, fromCounts, addSingles, Nat.add_comm, Nat.add_assoc,
    Nat.add_left_comm, Nat.max_comm, Nat.max_assoc, Nat.max_left_comm]

end Semantics
