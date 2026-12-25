import ReplyParadox.Connection

/-!
# Exchanging just the first slot

Work in the published, stable order by base score. Give the first slot to the
post with the greatest standalone score and give its former slot to the old
leader. On ties, keep the earlier post in the published order. No sorting by
standalone score takes place. All results concern exact rational arithmetic.
-/
namespace ReplyParadox.Swap

open Repair

/-- Leftmost maximum in the supplied, nonempty list. -/
def winner (p : Post) : List Post → Post
  | [] => p
  | q :: qs =>
    let w := winner q qs
    if p.adjusted < w.adjusted then w else p

/-- The first strictly better maximum receives the first slot.
`replace` changes the first occurrence and leaves all others in place. -/
def exchange : List Post → List Post
  | [] => []
  | p :: ps =>
    let w := winner p ps
    if p.adjusted < w.adjusted then w :: ps.replace w p else p :: ps

def score (ps : List Post) : List Award :=
  (exchange (ordered Post.base ps)).zipIdx.map fun (p, k) => ⟨p, factor k⟩

private theorem winner_spec (p : Post) (ps : List Post) :
    ∃ as bs, p :: ps = as ++ winner p ps :: bs ∧
      (∀ r ∈ as, r.adjusted < (winner p ps).adjusted) ∧
      (∀ r ∈ bs, r.adjusted ≤ (winner p ps).adjusted) := by
  induction ps generalizing p with
  | nil => exact ⟨[], [], by simp [winner]⟩
  | cons q qs ih =>
    obtain ⟨as,bs,shape,front,back⟩ := ih q
    simp only [winner]
    split
    · exact ⟨p :: as, bs, congrArg (p :: ·) shape, by simp_all, back⟩
    · rename_i h
      refine ⟨[], q :: qs, rfl, by simp, ?_⟩
      intro r hr
      rw [shape] at hr
      simp only [List.mem_append, List.mem_cons] at hr
      grind

theorem winner_max (p : Post) (ps : List Post) :
    ∀ r ∈ p :: ps, r.adjusted ≤ (winner p ps).adjusted := by
  obtain ⟨as, bs, shape, front, back⟩ := winner_spec p ps
  intro r hr
  rw [shape] at hr
  simp only [List.mem_append, List.mem_cons] at hr
  grind

/-- A list either stays put or exchanges exactly two positions. The prefix
before the selected challenger contains no other maximal post. -/
theorem exchange_cases (p : Post) (ps : List Post) :
    exchange (p :: ps) = p :: ps ∨
    ∃ (as : List Post) (q : Post) (bs : List Post), ps = as ++ q :: bs ∧
      exchange (p :: ps) = q :: (as ++ p :: bs) ∧ p.adjusted < q.adjusted ∧
      (∀ r ∈ as, r.adjusted < q.adjusted) ∧ (∀ r ∈ bs, r.adjusted ≤ q.adjusted) := by
  simp only [exchange]
  split
  · rename_i improves
    right
    obtain ⟨as, bs, shape, front, back⟩ := winner_spec p ps
    cases as with
    | nil =>
      have he : p = winner p ps := (List.cons.inj shape).1
      grind
    | cons h hs =>
      have eq := List.cons.inj shape
      have pre : ∀ r ∈ hs, r.adjusted < (winner p ps).adjusted :=
        fun r hr => front r (List.mem_cons_of_mem _ hr)
      have absent : winner p ps ∉ hs := by
        intro hw
        exact Rat.lt_irrefl (pre _ hw)
      refine ⟨hs, winner p ps, bs, eq.2, ?_, improves, pre, back⟩
      exact congrArg (winner p ps :: ·)
        ((congrArg (fun l : List Post => l.replace (winner p ps) p) eq.2).trans
          (by change (hs ++ winner p ps :: bs).replace (winner p ps) p = _
              rw [List.replace_append_right absent, List.replace_cons_self]))
  · exact Or.inl rfl

theorem exchange_perm (ps : List Post) : (exchange ps).Perm ps := by
  cases ps with
  | nil => exact .refl []
  | cons p ps =>
    rcases exchange_cases p ps with h | ⟨as, q, bs, shape, sw, _⟩
    · rw [h]
    · rw [sw, shape]
      exact (List.perm_middle.cons q).trans
        ((List.Perm.swap p q _).trans (List.perm_middle.symm.cons p))

@[simp] theorem assigned (ps : List Post) :
    (score ps).map Award.post = exchange (ordered Post.base ps) := by
  unfold score
  rw [List.map_map]
  exact List.zipIdx_map_fst _ _

theorem preserves_candidates (ps : List Post) : ((score ps).map Award.post).Perm ps := by
  rw [assigned]
  exact (exchange_perm _).trans (List.mergeSort_perm _ _)

theorem same_diversity (ps : List Post) :
    (score ps).map Award.multiplier = (original ps).map Award.multiplier := by
  rw [original, schedule, score, List.map_map]
  change ((exchange (ordered Post.base ps)).zipIdx.map (factor ∘ Prod.snd)) = _
  rw [← List.map_map, List.zipIdx_map_snd, List.range_eq_range', (exchange_perm _).length_eq]
  simp [ordered]

private theorem default_bounds {ps : List Post} {p q : Post} {rest : List Post}
    (valid : ∀ t ∈ ps, 0 ≤ t.base ∧ 3/4 ≤ t.weight ∧ t.weight ≤ 1)
    (ho : ordered Post.base ps = p :: rest) (hq : q ∈ rest)
    {k : Nat} (hk : 1 ≤ k) :
    q.adjusted * factor k ≤ p.base * (5/8) ∧ p.base * (3/4) ≤ p.adjusted ∧ 0 ≤ p.base := by
  have desc := ordered_descending Post.base ps
  rw [ho] at desc
  have order := (List.pairwise_cons.mp desc).1 q hq
  have hp0 := valid p (List.mem_mergeSort.mp (by change p ∈ ordered Post.base ps; simp [ho]))
  have hq0 := valid q (List.mem_mergeSort.mp (by change q ∈ ordered Post.base ps; simp [ho, hq]))
  have h1 := Rat.mul_le_mul_of_nonneg_left hq0.2.2 hq0.1
  have h2 := Rat.mul_le_mul_of_nonneg_left hp0.2.1 hp0.1
  have h3 := Rat.mul_le_mul_of_nonneg_left (factor_anti hk)
    (Rat.mul_nonneg hq0.1 (show 0 ≤ q.weight by grind))
  rw [factor_one] at h3
  unfold Post.adjusted
  grind

/-- With the standard weights, even the largest secondary diversity factor
is smaller than the smallest individual factor. In the published order this
makes the old leader an upper bound on every other final score. -/
theorem original_leader {ps : List Post} {p q : Post} {rest : List Post}
    (valid : ∀ t ∈ ps, 0 ≤ t.base ∧ 3/4 ≤ t.weight ∧ t.weight ≤ 1)
    (ho : ordered Post.base ps = p :: rest) (hq : q ∈ rest)
    {k : Nat} (hk : 1 ≤ k) : q.adjusted * factor k ≤ p.adjusted := by
  have bounds := default_bounds valid ho hq hk
  grind

/-- The previous inequality is strict whenever the old leader has positive base score. -/
theorem original_leader_strict {ps : List Post} {p q : Post} {rest : List Post}
    (valid : ∀ t ∈ ps, 0 ≤ t.base ∧ 3/4 ≤ t.weight ∧ t.weight ≤ 1)
    (ho : ordered Post.base ps = p :: rest) (hq : q ∈ rest)
    {k : Nat} (hk : 1 ≤ k) (positive : 0 < p.base) :
    q.adjusted * factor k < p.adjusted := by
  have bounds := default_bounds valid ho hq hk
  grind

/-- A strict swap can only happen above zero. -/
theorem leader_positive {ps : List Post} {p q : Post} {rest : List Post}
    (valid : ∀ t ∈ ps, 0 ≤ t.base ∧ 3/4 ≤ t.weight ∧ t.weight ≤ 1)
    (ho : ordered Post.base ps = p :: rest) (hq : q ∈ rest)
    (improves : p.adjusted < q.adjusted) : 0 < p.base := by
  have bounds := default_bounds valid ho hq (k := 1) (by decide)
  rw [factor_one] at bounds
  grind

private theorem winner_front (p : Post) (ps : List Post) :
    ∃ tail, exchange (p :: ps) = winner p ps :: tail := by
  simp only [exchange]
  split
  · exact ⟨_, rfl⟩
  · rename_i h
    cases ps with
    | nil => exact ⟨[], rfl⟩
    | cons q qs =>
      simp only [winner] at *
      split <;> grind

/-- The exchange achieves the same maximum as a full re-sort. -/
theorem best_swap {ps : List Post} (h : Nonnegative ps) :
    best (score ps) = peak (ps.map Post.adjusted) := by
  apply Rat.le_antisymm
  · apply peak_le (peak_nonnegative _)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hp := (preserves_candidates ps).mem_iff.mp
      (List.mem_map_of_mem (f := Award.post) ha)
    have cap : a.multiplier ≤ 1 := by
      have hm := List.mem_map_of_mem (f := Award.multiplier) ha
      rw [same_diversity, original, schedule] at hm
      obtain ⟨k, _, he⟩ := List.mem_map.mp hm
      rw [← he]
      exact factor_cap _
    have bound := Rat.mul_le_mul_of_nonneg_left cap (h _ hp)
    rw [Rat.mul_one] at bound
    exact Rat.le_trans bound (le_peak (List.mem_map_of_mem hp))
  · apply peak_le (peak_nonnegative _)
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hm : r ∈ ordered Post.base ps := List.mem_mergeSort.mpr hr
    cases ho : ordered Post.base ps with
    | nil => rw [ho] at hm; contradiction
    | cons p rest =>
      rw [ho] at hm
      apply Rat.le_trans (winner_max p rest r hm)
      obtain ⟨tail, ht⟩ := winner_front p rest
      apply le_peak
      simp [score, ho, ht, List.zipIdx_cons, Award.score]

theorem pointwise_monotone {ps qs : List Post}
    (hlen : ps.length = qs.length)
    (base0 : ∀ p ∈ ps, 0 ≤ p.base)
    (weight0 : ∀ p ∈ ps, 0 ≤ p.weight)
    (improve : ∀ i (hi : i < ps.length) (hj : i < qs.length),
      ps[i].weight = qs[i].weight ∧ ps[i].base ≤ qs[i].base) :
    best (score ps) ≤ best (score qs) := by
  have hp : Nonnegative ps := fun p h => Rat.mul_nonneg (base0 p h) (weight0 p h)
  have hq : Nonnegative qs := by
    intro q h
    obtain ⟨i, hj, rfl⟩ := List.mem_iff_getElem.mp h
    have hi : i < ps.length := by omega
    obtain ⟨hw, hb⟩ := improve i hi hj
    unfold Post.adjusted
    rw [← hw]
    exact Rat.mul_nonneg (Rat.le_trans (base0 _ (List.getElem_mem hi)) hb)
      (weight0 _ (List.getElem_mem hi))
  rw [best_swap hp, best_swap hq, ← best_repaired hp, ← best_repaired hq]
  exact Repair.pointwise_monotone hlen base0 weight0 improve

/-- Posting more never lowers the author's best score. The old posts keep their
starting scores and weights. Input order may change. -/
theorem posting_monotone {ps qs : List Post} (h : Nonnegative qs)
    (sub : ∀ p ∈ ps, p ∈ qs) : best (score ps) ≤ best (score qs) := by
  rw [best_swap fun p hp => h p (sub p hp), best_swap h]
  apply peak_le (peak_nonnegative _)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact le_peak (List.mem_map_of_mem (sub p hp))


/-! ## Pairwise comparisons

A tie on the standalone score goes to the higher base score. A tie on both
goes to the earlier input. This second tie-breaker matters because we start
from the published order and only exchange on a strict improvement.
-/

def priority (x y : Duels.Post) : Prop :=
  Duels.individual y < Duels.individual x ∨
  (Duels.individual x = Duels.individual y ∧
    (y.base < x.base ∨ (x.base = y.base ∧ x.index < y.index)))

instance (x y : Duels.Post) : Decidable (priority x y) := by
  unfold priority
  infer_instance

open Connection in
/-- Order produced by an actual exchange on two posts of one author. -/
theorem exchange_pair (x y : Duels.Post) (h : x.index < y.index) :
    exchange (ordered Post.base [embed x, embed y]) =
      if priority x y then [embed x, embed y] else [embed y, embed x] := by
  have base : ∀ t, (embed t).base = t.base := fun _ => rfl
  rw [ordered_pair]
  simp only [base]
  split <;> simp only [exchange, winner, embed_adjusted, priority]
    <;> split <;> simp <;> grind

/-- Run the per-author list scorer on the two-item batch in input order. -/
def batch (x y : Duels.Post) : List (Nat × Rat) :=
  let awards := if x.author = y.author then score [Connection.embed x, Connection.embed y]
                else score [Connection.embed x] ++ score [Connection.embed y]
  awards.map fun a => (a.post.id, a.score)

def against (x y : Duels.Post) : Rat :=
  if x.author = y.author ∧ priority y x then Duels.individual x * (5/8)
  else Duels.individual x

theorem pair_scores (x y : Duels.Post) (order : x.index < y.index) :
    (batch x y).lookup x.index = some (against x y) ∧
    (batch x y).lookup y.index = some (against y x) := by
  have ne := Nat.ne_of_lt order
  have xne := beq_eq_false_iff_ne.mpr ne
  have yne := beq_eq_false_iff_ne.mpr (Ne.symm ne)
  have id : ∀ t, (Connection.embed t).id = t.index := fun _ => rfl
  by_cases same : x.author = y.author
  · have yx : priority y x ↔ ¬ priority x y := by unfold priority; grind
    simp [batch, same, score, exchange_pair x y order, against, yx]
    split <;> simp [List.zipIdx_cons, Award.score, factor_one, List.lookup_cons, id, xne, yne]
  · simp [batch, same, Ne.symm same, score, ordered, against, exchange, winner,
      List.zipIdx_cons, Award.score, id, List.lookup_cons, yne]

/-- Compare the two scores, restoring the fixed input order first. -/
def wins (x y : Duels.Post) : Prop :=
  let scores := if x.index < y.index then batch x y else batch y x
  x.index ≠ y.index ∧ ∃ a b, scores.lookup x.index = some a ∧
    scores.lookup y.index = some b ∧ b < a

theorem wins_iff (x y : Duels.Post) :
    wins x y ↔ x.index ≠ y.index ∧ against y x < against x y := by
  rcases Nat.lt_trichotomy x.index y.index with h | h | h
  · obtain ⟨hx, hy⟩ := pair_scores x y h
    simp [wins, h, hx, hy]
  · simp [wins, h]
  · obtain ⟨hy, hx⟩ := pair_scores y x h
    simp [wins, Nat.not_lt_of_ge (Nat.le_of_lt h), hx, hy]

private theorem nonnegative {x : Duels.Post} (h : 0 ≤ x.base) : 0 ≤ Duels.individual x := by
  unfold Duels.individual
  split <;> grind

theorem win_priority {x y : Duels.Post} (hx : 0 ≤ x.base) (hy : 0 ≤ y.base)
    (win : wins x y) : priority x y := by
  have nx := nonnegative hx
  have ny := nonnegative hy
  rw [wins_iff] at win
  simp only [against, priority] at win ⊢
  grind

theorem chain_priority {ι : Type} (posts : ι → Duels.Post)
    (valid : ∀ i, 0 ≤ (posts i).base) {i j : ι}
    (path : Relation.TransGen (fun k l => wins (posts k) (posts l)) i j) :
    priority (posts i) (posts j) := by
  induction path with
  | single h => exact win_priority (valid _) (valid _) h
  | tail _ h ih =>
    have step := win_priority (valid _) (valid _) h
    unfold priority at ih step ⊢
    grind

/-- Any positive-length cycle of strict two-post wins is impossible. -/
theorem no_cycles {ι : Type} (posts : ι → Duels.Post)
    (valid : ∀ i, 0 ≤ (posts i).base) (i : ι) :
    ¬ Relation.TransGen (fun k l => wins (posts k) (posts l)) i i := by
  intro path
  have impossible := chain_priority posts valid path
  unfold priority at impossible
  grind

end ReplyParadox.Swap
