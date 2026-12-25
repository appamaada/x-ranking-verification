import Std

/-!
The executable reference enumerates feasible matchings. The Rust selector uses
augmenting paths to answer the corresponding completion questions efficiently.
A candidate is an ID. Its metadata and its eligibility are fixed for a comparison.
-/
namespace ThreadChoice

abbrev Page := List Nat
abbrev Score := Nat → Rat

structure Batch where
  eligible : Page
  author : Nat → Nat
  thread : Nat → Nat
  limit : Nat

def Valid (b : Batch) (xs : Page) :=
  xs ⊆ b.eligible ∧ xs.length ≤ b.limit ∧ (xs.map b.thread).Nodup

def Match (b : Batch) (xs : Page) := Valid b xs ∧ (xs.map b.author).Nodup

/-- Lists with no repeated author or thread, in all possible orders, up to n.
This intentionally slow specification is for proofs and small examples. -/
def choices (b : Batch) : Nat → List Page
  | 0 => [[]]
  | n+1 => [] :: (choices b n).flatMap fun xs =>
      (b.eligible.filter fun x =>
        decide (b.author x ∉ xs.map b.author ∧ b.thread x ∉ xs.map b.thread)).map
        (fun x => x :: xs)

theorem choices_iff (b : Batch) (n : Nat) (xs : Page) :
    xs ∈ choices b n ↔ xs ⊆ b.eligible ∧ xs.length ≤ n ∧
      (xs.map b.thread).Nodup ∧ (xs.map b.author).Nodup := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [choices]
  | succ n ih =>
    cases xs with
    | nil => simp [choices]
    | cons x xs =>
      simp only [choices,List.mem_cons,List.mem_flatMap,List.mem_map,List.mem_filter,
        decide_eq_true_eq,List.cons.injEq, List.cons_subset, List.length_cons,
        Nat.succ_le_succ_iff,List.map_cons,List.nodup_cons,ih]
      constructor
      · rintro (contra | ⟨ys,hy,z,hz,hxy⟩)
        · contradiction
        · rcases hxy with ⟨rfl,rfl⟩; grind
      · intro h
        right
        exact ⟨xs, by grind,x, by grind,rfl,rfl⟩

theorem feasible (b : Batch) (xs : Page) : xs ∈ choices b b.limit ↔ Match b xs := by
  rw [choices_iff]; unfold Match Valid; grind

def width : List Page → Nat
  | [] => 0
  | xs :: xss => max xs.length (width xss)

theorem upper {fs : List Page} {xs : Page} (h : xs ∈ fs) : xs.length ≤ width fs := by
  induction fs with
  | nil => contradiction
  | cons a fs ih =>
    rw [width]
    rcases List.mem_cons.mp h with rfl | m
    · omega
    · have := ih m; omega

theorem attained {fs : List Page} (h : fs ≠ []) : ∃ xs ∈ fs, xs.length = width fs := by
  induction fs with
  | nil => contradiction
  | cons a fs ih =>
    by_cases large : width fs ≤ a.length
    · exact ⟨a,by simp,by simp [width,Nat.max_eq_left large]⟩
    · obtain ⟨xs,mem,eq⟩ := ih (by intro e; rw [e,width] at large; omega)
      exact ⟨xs,by simp [mem],by rw [width]; omega⟩

def tier (b : Batch) :=
  let fs := choices b b.limit
  let n := width fs
  fs.filter (fun xs => decide (xs.length = n))

theorem tier_iff (b : Batch) (xs : Page) :
    xs ∈ tier b ↔ Match b xs ∧ ∀ ys, Match b ys → ys.length ≤ xs.length := by
  simp only [tier,List.mem_filter,decide_eq_true_eq,feasible]
  have ok : [] ∈ choices b b.limit := (feasible b []).mpr (by simp [Match,Valid])
  obtain ⟨zs,hz,w⟩ := attained (List.ne_nil_of_mem ok)
  constructor
  · rintro ⟨hm,eq⟩
    exact ⟨hm,fun ys hy => eq.symm ▸ upper ((feasible b ys).mpr hy)⟩
  · rintro ⟨hm,h⟩
    have := h zs ((feasible b zs).mp hz)
    have := upper ((feasible b xs).mpr hm)
    exact ⟨hm,by omega⟩

theorem tier_nonempty (b : Batch) : tier b ≠ [] := by
  have ok : [] ∈ choices b b.limit := (feasible b []).mpr (by simp [Match,Valid])
  obtain ⟨zs,hz,w⟩ := attained (List.ne_nil_of_mem ok)
  exact List.ne_nil_of_mem (show zs ∈ tier b from List.mem_filter.mpr ⟨hz,decide_eq_true w⟩)

/-- At each step, keep all completions containing the next candidate
if any such completion remains. -/
def narrow (x : Nat) (fs : List Page) :=
  let yes := fs.filter fun xs => decide (x ∈ xs)
  if yes = [] then fs else yes

theorem narrow_iff (x : Nat) (xs : Page) (fs : List Page) :
    xs ∈ narrow x fs ↔ xs ∈ fs ∧ ((∃ ys ∈ fs, x ∈ ys) → x ∈ xs) := by
  unfold narrow
  dsimp only
  split
  · rename_i h
    simp [List.filter_eq_nil_iff] at h
    grind
  · rename_i h
    simp [List.filter_eq_nil_iff] at h
    simp only [List.mem_filter,decide_eq_true_eq]
    grind

theorem narrow_ne (x : Nat) {fs : List Page} (h : fs ≠ []) : narrow x fs ≠ [] := by
  unfold narrow
  dsimp only
  split <;> assumption

def choose : Page → List Page → Page
  | [], fs => fs.headD []
  | x :: xs, fs => choose xs (narrow x fs)

theorem choose_mem (order : Page) (fs : List Page) (h : fs ≠ []) :
    choose order fs ∈ fs := by
  induction order generalizing fs with
  | nil => cases fs with
    | nil => contradiction
    | cons => simp [choose]
  | cons x xs ih =>
    exact ((narrow_iff _ _ _).mp (ih _ (narrow_ne x h))).1

end ThreadChoice
