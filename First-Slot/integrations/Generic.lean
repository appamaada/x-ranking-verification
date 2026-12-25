import ValueModel.Creators

/-!
# The proposed ordering in the x-formalize list model

This file imports Asher Feldman's original definitions, including the actual
index sort, author counts, diversity function and final multiplication. It
proves a change to the list model. The upstream extraction theorem targets
the published ordering and does not establish refinement for a patched binary.

We use only the upstream total preorder. No associativity of multiplication
is needed. The output remains (adjusted × diversity) × network weight.
-/

open Aeneas Aeneas.Std Result value_model

namespace ReplyParadox.Generic

variable {R : Type} {I : Real R} (L : Laws I) (w : ValueModelWeights R)
  (ctx : QueryScoringContext R) (cs : List (CandidateScoringInputs R))
  (adj : List R)

/-- An author's identifier as used by the pool-count loop. -/
def ids := cs.map (·.author_id)

/-- One change: use the individual score as the key for diversity. -/
def keys : List R :=
  (adj.zip cs).map fun (s,c) => L.mul s (oonFactor L w ctx c)

/-- This parameterizes only the key. Neither the score being multiplied
nor the order of the two multiplications changes. -/
def scoreWith (orderKeys : List R) : List R :=
  finalOf L adj (mults L w ctx cs (divs L w (ids cs) orderKeys)) cs

def patched : List R :=
  scoreWith L w ctx cs adj (keys L w ctx cs adj)

variable (F : CandidateScoringInputs R → R) (B : R → R → R) (lift : Option (Nat × Nat))

def repairedValueScores : List R :=
  patched L w ctx cs (adjOf L w F B cs lift)

theorem published_eq :
    valueScores L w ctx F B cs lift =
      scoreWith L w ctx cs (adjOf L w F B cs lift) (adjOf L w F B cs lift) := rfl

theorem keys_length (ha : adj.length = cs.length) :
    (keys L w ctx cs adj).length = cs.length := by
  simp [keys, ha]

theorem keys_getD (ha : adj.length = cs.length) (i : Nat) (hi : i < cs.length) :
    (keys L w ctx cs adj).getD i L.zero = L.mul (adj.getD i L.zero) (oonFactor L w ctx cs[i]) := by
  simp only [keys, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_zip, Option.map_some, Option.getD_some]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem scoreWith_length (ha : adj.length = cs.length) (ks : List R) :
    (scoreWith L w ctx cs adj ks).length = cs.length := by
  have hd : (divs L w (ids cs) ks).length = cs.length := by
    unfold divs; split <;> simp [ids, poolCounts_length]
  simp [scoreWith, finalOf, mults, ha, hd]

theorem scoreWith_getD (ha : adj.length = cs.length) (ks : List R) (i : Nat)
    (hi : i < cs.length) :
    (scoreWith L w ctx cs adj ks).getD i L.zero =
      L.mul (L.mul (adj.getD i L.zero) ((divs L w (ids cs) ks).getD i L.zero))
        (oonFactor L w ctx cs[i]) := by
  have hd : (divs L w (ids cs) ks).length = cs.length := by
    unfold divs; split <;> simp [ids, poolCounts_length]
  unfold scoreWith
  generalize divs L w (ids cs) ks = ds at *
  simp only [finalOf, mults, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_zip, List.getElem_map, Option.map_some, Option.getD_some]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

/-- Assumptions in addition to the upstream `Laws`. Its multiplication-by-one
law covers only the opposite inequality. Only reachable counts need bounds. -/
structure Bounds (n : Nat) : Prop where
  network : L.le L.zero ctx.effective_oon_weight
  unit : ∀ s, L.le s (L.mul s L.one)
  first : divMult L w 0 = L.one
  cap : ∀ k < n, L.le (divMult L w k) L.one

theorem network_nonneg {n : Nat} (h : Bounds L w ctx n) (c : CandidateScoringInputs R) :
    L.le L.zero (oonFactor L w ctx c) := by
  unfold oonFactor
  split
  · exact h.network
  · exact L.zero_le_one

/-- In a sorted index list choose the first occurrence of this author. Its
count is zero and its key dominates all keys of that author. -/
theorem first_in_order (authors : List U64) (ks : List R) (hlen : ks.length = authors.length)
    (a : U64) (present : ∃ i < authors.length, authors.getD i 0#u64 = a) :
    ∃ j < authors.length, authors.getD j 0#u64 = a ∧
      (poolCounts authors (insSort L.ltb ks)).getD j 0 = 0 ∧
      ∀ i < authors.length, authors.getD i 0#u64 = a →
        L.le (ks.getD i L.zero) (ks.getD j L.zero) := by
  let ord := insSort L.ltb ks
  have perm : ord.Perm (List.range ks.length) := insSort_perm L.ltb ks
  have mem (i : Nat) : i ∈ ord ↔ i < authors.length := by
    rw [perm.mem_iff, List.mem_range, hlen]
  let matchesAuthor := fun i => decide (authors.getD i 0#u64 = a)
  let r := ord.findIdx matchesAuthor
  have hr : r < ord.length := by
    obtain ⟨i, hi, hia⟩ := present
    exact List.findIdx_lt_length.mpr ⟨i, (mem i).mpr hi, decide_eq_true hia⟩
  have spec := (List.findIdx_eq (p := matchesAuthor) hr).mp rfl
  have same : authors.getD ord[r] 0#u64 = a := of_decide_eq_true spec.1
  refine ⟨ord[r], (mem _).mp (List.getElem_mem hr), same, ?_, ?_⟩
  · have noDuplicates : ord.Nodup := perm.nodup_iff.mpr List.nodup_range
    rw [poolCounts_at authors ord noDuplicates (fun i hi => (mem i).mp hi) r hr, same]
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    have earlier : k < r := by rw [List.length_take] at hk; omega
    exact Bool.eq_false_iff.mp (spec.2 k earlier)
  · intro i hi hia
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((mem i).mpr hi)
    have hge : r ≤ k := by
      by_contra h
      have impossible : matchesAuthor ord[k] = true := decide_eq_true hia
      rw [spec.2 k (by omega)] at impossible
      contradiction
    rcases Nat.eq_or_lt_of_le hge with h | h
    · subst k; exact L.le_refl _
    · exact List.pairwise_iff_getElem.mp (descending_ltb L ks L.zero) r k hr hk h

theorem diversity_cap (h : Bounds L w ctx cs.length) (ks : List R)
    (hlen : ks.length = cs.length) (i : Nat) (hi : i < cs.length) :
    L.le ((divs L w (ids cs) ks).getD i L.zero) L.one := by
  have hid : (ids cs).length = cs.length := by simp [ids]
  unfold divs
  split
  · let ord := insSort L.ltb ks
    have perm : ord.Perm (List.range ks.length) := insSort_perm L.ltb ks
    have hol : ord.length = cs.length := by rw [perm.length_eq, List.length_range, hlen]
    have mem (j : Nat) : j ∈ ord ↔ j < cs.length := by
      rw [perm.mem_iff, List.mem_range, hlen]
    have hnd := perm.nodup_iff.mpr List.nodup_range
    have hb : ∀ j ∈ ord, j < (ids cs).length := fun j hj => by
      rw [hid]; exact (mem j).mp hj
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((mem i).mpr hi)
    have hcount := poolCounts_at (ids cs) ord hnd hb r hr
    have hlt : ord[r] < (poolCounts (ids cs) ord).length := by
      rw [poolCounts_length, hid]; exact hi
    have hbound := countBefore_le (ids cs) ord ((ids cs).getD ord[r] 0#u64) r
    change L.le (((poolCounts (ids cs) ord).map (divMult L w)).getD ord[r] L.zero) L.one
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at hcount ⊢
    rw [hcount]
    exact h.cap _ (Nat.lt_of_le_of_lt hbound (by omega))
  · simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (List.replicate (ids cs).length L.one).length by simp [hid, hi]),
      List.getElem_replicate, Option.getD_some]
    exact L.le_refl _

/-- Neither the published nor the repaired ordering can exceed a post's
individual score. This upper bound works for every ordering of the right size. -/
theorem individual_cap (h : Bounds L w ctx cs.length) (ha : adj.length = cs.length)
    (ks : List R) (hlen : ks.length = cs.length) (i : Nat) (hi : i < cs.length)
    (hn : L.le L.zero (adj.getD i L.zero)) :
    L.le ((scoreWith L w ctx cs adj ks).getD i L.zero)
      ((keys L w ctx cs adj).getD i L.zero) := by
  rw [scoreWith_getD L w ctx cs adj ha ks i hi, keys_getD L w ctx cs adj ha i hi]
  apply L.mul_mono_nonneg (network_nonneg L w ctx h cs[i])
  rw [L.mul_comm]
  exact L.le_trans (L.mul_mono_nonneg hn (diversity_cap L w ctx cs h ks hlen i hi))
    (L.one_mul_le _)

/-- Every represented author has a single post whose repaired final score
weakly dominates all of that author's individual scores. -/
theorem author_witness (h : Bounds L w ctx cs.length) (ha : adj.length = cs.length)
    (a : U64) (present : ∃ i < cs.length, (ids cs).getD i 0#u64 = a) :
    ∃ j < cs.length, (ids cs).getD j 0#u64 = a ∧
      ∀ i < cs.length, (ids cs).getD i 0#u64 = a →
        L.le ((keys L w ctx cs adj).getD i L.zero)
          ((patched L w ctx cs adj).getD j L.zero) := by
  let ks := keys L w ctx cs adj
  have hid : (ids cs).length = cs.length := by simp [ids]
  have hk : ks.length = (ids cs).length := by
    rw [hid]; exact keys_length L w ctx cs adj ha
  obtain ⟨j, hj, hja, zero, top⟩ := first_in_order L (ids cs) ks hk a (by rwa [hid])
  rw [hid] at hj top
  have hd : (divs L w (ids cs) ks).getD j L.zero = L.one := by
    unfold divs
    split
    · have hlt : j < (poolCounts (ids cs) (insSort L.ltb ks)).length := by
        rw [poolCounts_length, hid]; exact hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
        Option.map_some, Option.getD_some] at zero ⊢
      rw [zero, h.first]
    · simp [List.getD_eq_getElem?_getD, hid, hj]
  refine ⟨j, hj, hja, ?_⟩
  intro i hi hia
  apply L.le_trans (top i hi hia)
  change L.le ((keys L w ctx cs adj).getD j L.zero)
    ((scoreWith L w ctx cs adj ks).getD j L.zero)
  rw [scoreWith_getD L w ctx cs adj ha ks j hj, hd, keys_getD L w ctx cs adj ha j hj]
  exact L.mul_mono_nonneg (network_nonneg L w ctx h cs[j]) (h.unit _)

/-- For the same batch, one repaired post weakly beats *every* original
score of this author. In particular it beats the author's published maximum.
The adjusted scores here are the full upstream `adjOf`, not free inputs. -/
theorem dominates_published (h : Bounds L w ctx cs.length)
    (a : U64) (present : ∃ i < cs.length, (ids cs).getD i 0#u64 = a)
    (hn : ∀ i < cs.length, L.le L.zero ((adjOf L w F B cs lift).getD i L.zero)) :
    ∃ j < cs.length, (ids cs).getD j 0#u64 = a ∧
      ∀ i < cs.length, (ids cs).getD i 0#u64 = a →
        L.le ((valueScores L w ctx F B cs lift).getD i L.zero)
          ((repairedValueScores L w ctx cs F B lift).getD j L.zero) := by
  have ha := adjOf_length L w F B cs lift
  obtain ⟨j, hj, hja, hw⟩ := author_witness L w ctx cs _ h ha a present
  refine ⟨j, hj, hja, ?_⟩
  intro i hi hia
  exact L.le_trans (individual_cap L w ctx cs _ h ha _ ha i hi (hn i hi)) (hw i hi hia)

/-- Compare two batches, even if they differ on other authors. For each
old post by the author require a matching new one with the same individual
multiplier and a weakly larger adjusted score. Then a single new final
score of this author weakly dominates all of their old final scores.
This is the maximum monotonicity property without tie-breaking assumptions. -/
theorem author_monotone (cs' : List (CandidateScoringInputs R)) (adj' : List R)
    (h : Bounds L w ctx cs.length) (h' : Bounds L w ctx cs'.length)
    (ha : adj.length = cs.length) (ha' : adj'.length = cs'.length)
    (a : U64) (present : ∃ i < cs.length, (ids cs).getD i 0#u64 = a)
    (hn : ∀ i < cs.length, L.le L.zero (adj.getD i L.zero))
    (improve : ∀ i (hi : i < cs.length), (ids cs).getD i 0#u64 = a →
      ∃ j, ∃ hj : j < cs'.length, (ids cs').getD j 0#u64 = a ∧
        oonFactor L w ctx cs[i] = oonFactor L w ctx cs'[j] ∧
        L.le (adj.getD i L.zero) (adj'.getD j L.zero)) :
    ∃ j < cs'.length, (ids cs').getD j 0#u64 = a ∧
      ∀ i < cs.length, (ids cs).getD i 0#u64 = a →
        L.le ((patched L w ctx cs adj).getD i L.zero)
          ((patched L w ctx cs' adj').getD j L.zero) := by
  have present' : ∃ j < cs'.length, (ids cs').getD j 0#u64 = a := by
    obtain ⟨i, hi, hia⟩ := present
    obtain ⟨j, hj, hja, _⟩ := improve i hi hia
    exact ⟨j, hj, hja⟩
  obtain ⟨j, hj, hja, hw⟩ := author_witness L w ctx cs' adj' h' ha' a present'
  refine ⟨j, hj, hja, ?_⟩
  intro i hi hia
  obtain ⟨k, hk, hka, hfactor, hbase⟩ := improve i hi hia
  have upper := individual_cap L w ctx cs adj h ha _ (keys_length L w ctx cs adj ha) i hi (hn i hi)
  refine L.le_trans upper (L.le_trans ?_ (hw k hk hka))
  rw [keys_getD L w ctx cs adj ha i hi, keys_getD L w ctx cs' adj' ha' k hk, hfactor]
  exact L.mul_mono_nonneg (network_nonneg L w ctx h' cs'[k]) hbase

/-! ## Exact preservation of the per-author diversity schedule -/

/-- Number the matches in an arbitrary index order by how many earlier
matches they have. The result is exactly 0, ..., number of matches - 1. -/
private theorem match_numbers (p : Nat → Bool) (ord : List Nat) :
    (ord.zipIdx.filter (fun z => p z.1)).map (fun z => (ord.take z.2).countP p) =
      List.range (ord.countP p) := by
  induction ord using List.reverseRecOn with
  | nil => simp
  | append_singleton xs i ih =>
    rw [List.zipIdx_append, List.filter_append, List.map_append]
    have prev :
        ((xs.zipIdx.filter (fun z => p z.1)).map
          (fun z => ((xs ++ [i]).take z.2).countP p)) = List.range (xs.countP p) := by
      rw [← ih]
      apply List.map_congr_left
      intro z hz
      have h := List.mem_zipIdx (List.mem_filter.mp hz).1
      rw [List.take_append_of_le_length (by omega)]
    rw [prev]
    cases hi : p i <;>
      simp [hi, List.countP_append, List.range_succ]

def belongs (a : U64) (i : Nat) := decide ((ids cs).getD i 0#u64 = a)

/-- Read off one author's assigned multipliers in the actual order used
to allocate them, allowing interleaving by arbitrary other authors. -/
def diversityTrace (ks : List R) (a : U64) : List R :=
  let ord := insSort L.ltb ks
  (ord.zipIdx.filter (fun z => belongs cs a z.1)).map
    (fun z => (divs L w (ids cs) ks).getD z.1 L.zero)

theorem diversity_schedule (ks : List R) (hlen : ks.length = cs.length) (a : U64) :
    diversityTrace L w cs ks a =
      (List.range ((List.range cs.length).countP (belongs cs a))).map
        (fun k => if w.enable_author_diversity then divMult L w k else L.one) := by
  let ord := insSort L.ltb ks
  have perm : ord.Perm (List.range cs.length) := hlen ▸ insSort_perm L.ltb ks
  have hb : ∀ i ∈ ord, i < (ids cs).length := by
    intro i hi
    have := List.mem_range.mp (perm.mem_iff.mp hi)
    simpa [ids] using this
  have nd := perm.nodup_iff.mpr List.nodup_range
  rw [← perm.countP_eq (belongs cs a), ← match_numbers, List.map_map]
  apply List.map_congr_left
  rintro ⟨i,r⟩ hmem
  obtain ⟨hm, ha⟩ := List.mem_filter.mp hmem
  change (i,r) ∈ ord.zipIdx at hm
  obtain ⟨_, hr, hi⟩ := List.mem_zipIdx hm
  simp only [Nat.zero_add, Nat.sub_zero] at hr hi
  have hr0 : r < ord.length := by omega
  have he : i = ord[r] := hi
  rw [he] at ha ⊢
  clear hm hi hr
  have hr := hr0
  have hia : (ids cs).getD ord[r] 0#u64 = a := of_decide_eq_true ha
  change (divs L w (ids cs) ks).getD ord[r] L.zero =
      if w.enable_author_diversity then divMult L w (countBefore (ids cs) ord r a) else L.one
  have hbound := hb ord[r] (List.getElem_mem hr)
  unfold divs
  cases hd : w.enable_author_diversity
  · simp [List.getD_eq_getElem?_getD, hbound]
  · have hcount := poolCounts_at (ids cs) ord nd hb r hr
    rw [hia] at hcount
    have hlt : ord[r] < (poolCounts (ids cs) ord).length := by
      rw [poolCounts_length]; exact hbound
    change ((poolCounts (ids cs) ord).map (divMult L w)).getD ord[r] L.zero =
      divMult L w (countBefore (ids cs) ord r a)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at hcount ⊢
    rw [hcount]

theorem same_diversity (ha : adj.length = cs.length) (a : U64) :
    diversityTrace L w cs (keys L w ctx cs adj) a = diversityTrace L w cs adj a := by
  rw [diversity_schedule L w cs _ (keys_length L w ctx cs adj ha),
    diversity_schedule L w cs adj ha]

/-- The same pointwise floor guarantee as in ValueModel.Creators, for
either ordering. As with the upper bound, keep both products in Rust order. -/
theorem kept_floor (h : Bounds L w ctx cs.length) (ha : adj.length = cs.length)
    (hf : L.le w.author_diversity_floor L.one)
    (pow : ∀ e, L.le L.zero (L.powf w.author_diversity_decay e))
    (ks : List R) (i : Nat) (hi : i < cs.length) (hn : L.le L.zero (adj.getD i L.zero)) :
    L.le (L.mul (L.mul (adj.getD i L.zero) w.author_diversity_floor) (oonFactor L w ctx cs[i]))
      ((scoreWith L w ctx cs adj ks).getD i L.zero) := by
  rw [scoreWith_getD L w ctx cs adj ha ks i hi]
  apply L.mul_mono_nonneg (network_nonneg L w ctx h cs[i])
  rw [L.mul_comm _ w.author_diversity_floor, L.mul_comm (adj.getD i L.zero)]
  apply L.mul_mono_nonneg hn
  have hd : (divs L w (ids cs) ks).length = cs.length := by
    unfold divs; split <;> simp [ids, poolCounts_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  unfold divs
  split
  · simp only [List.getElem_map]; exact divMult_ge_floor hf pow _
  · simp only [List.getElem_replicate]; exact hf

/-! ## An executable composition of the extracted loops

The new key traversal and the calls joining these functions are Lean code.
The weighted, bonus, cold-start, diversity and final-scoring loops are the
unmodified Aeneas extractions. Argument lists and refinement steps below
adapt Asher Feldman's ValueModel/Funs.lean and Batch.lean (Apache-2.0).
-/
open WP

def runKeys (I : Real R) (w : ValueModelWeights R) (ctx : QueryScoringContext R) :
    List (R × CandidateScoringInputs R) → Result (List R)
  | [] => ok []
  | (s,c) :: xs => do
    let classScore ← class_factor_score I w ctx c s
    let key ← match classScore with
      | some v => ok v
      | none => do
        let applyDiscount ← oon_applies I w c
        if applyDiscount then I.coreopsarithMulInst.mul s ctx.effective_oon_weight
        else ok s
    let rest ← runKeys I w ctx xs
    ok (key :: rest)

theorem runKeys_eq (ho : ctx.oon_factors = none) (hin : ctx.in_network_factors = none)
    (hu : ∀ s, L.mul s L.one = s) (xs : List (R × CandidateScoringInputs R)) :
    runKeys I w ctx xs =
      ok (xs.map fun (s,c) => L.mul s (oonFactor L w ctx c)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,c⟩ := x
    simp only [runKeys, class_factor_none L w ctx c s ho hin, oon_applies_eq, bind_ok,
      List.map_cons, oonFactor, ih]
    cases h : oonB w c <;> simp [hu, L.mul_eq]

def keySlice (I : Real R) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (cands : Slice (CandidateScoringInputs R)) (adjusted : alloc.vec.Vec R) :
    Result (Slice R) := do
  if w.enable_author_diversity then
    let ks ← runKeys I w ctx (adjusted.val.zip cands.val)
    if h : ks.length ≤ Usize.max then ok (Slice.from ks h) else fail .panic
  else ok (alloc.vec.Vec.deref adjusted)

def effectiveKeys :=
  if w.enable_author_diversity then keys L w ctx cs adj else adj

theorem keySlice_spec (ho : ctx.oon_factors = none) (hin : ctx.in_network_factors = none)
    (hu : ∀ s, L.mul s L.one = s)
    (cands : Slice (CandidateScoringInputs R)) (adjusted : alloc.vec.Vec R) :
    keySlice I w ctx cands adjusted ⦃ r =>
      r.val = effectiveKeys L w ctx cands.val adjusted.val ⦄ := by
  cases h : w.enable_author_diversity <;>
    simp [keySlice, h, effectiveKeys, runKeys_eq L w ctx ho hin hu,
      keys, alloc.vec.Vec.deref, WP.spec_ok]

/-- Same signature as the extracted `compute_value_scores`. On the
pre-offset path the upstream scorer is called unmodified. -/
def runRepaired (I : Real R) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (candidates : Slice (CandidateScoringInputs R)) : Result (ValueScores R) := do
  if w.multiplier_pre_offset then compute_value_scores I w ctx candidates
  else
    let (weights1, weighted) ← compute_value_scores_with_adjustment_loop0
      I w candidates (alloc.vec.Vec.new R) 0#usize
    let base ←
      compute_value_scores_with_adjustment_loop2 I weights1.favorite
        weights1.reply weights1.retweet weights1.photo_expand
        weights1.video_open weights1.click weights1.open_link
        weights1.profile_click weights1.vqv weights1.share
        weights1.share_via_dm weights1.share_via_copy_link weights1.dwell
        weights1.quote weights1.quoted_click weights1.quoted_vqv
        weights1.follow_author weights1.post_unexplored
        weights1.post_unexplored_include_out_of_network weights1.post_video
        weights1.grok_analyze weights1.completion
        weights1.completion_min_video_duration_ms weights1.not_interested
        weights1.block_author weights1.mute_author weights1.report
        weights1.not_dwelled weights1.cont_dwell_time
        weights1.cont_click_dwell_time weights1.video_continuation
        weights1.user_video_continuation weights1.profile_visit_secs
        weights1.min_video_duration_ms
        weights1.enable_quoted_vqv_duration_check
        weights1.bidirectional_follow_reply_weight_boost
        weights1.bidirectional_follow_dwell_weight_boost
        weights1.enable_author_diversity weights1.author_diversity_decay
        weights1.author_diversity_floor
        weights1.oon_rescore_in_network_replies_retweets
        weights1.multiplier_pre_offset weights1.multiplicative
        weights1.not_dwelled_power_exponent weights1.not_dwelled_power_offset
        weights1.engage_bias candidates weighted (alloc.vec.Vec.new R) 0#usize
    let adjusted ← apply_cold_start_decisions I (alloc.vec.Vec.deref base) candidates
    let ordering ← keySlice I weights1 ctx candidates adjusted
    let multipliers ← post_fusion_multipliers I weights1 ctx candidates ordering
    let scores ←
      compute_value_scores_with_adjustment_loop3 I weights1.favorite
        weights1.reply weights1.retweet weights1.photo_expand
        weights1.video_open weights1.click weights1.open_link
        weights1.profile_click weights1.vqv weights1.share
        weights1.share_via_dm weights1.share_via_copy_link weights1.dwell
        weights1.quote weights1.quoted_click weights1.quoted_vqv
        weights1.follow_author weights1.post_unexplored
        weights1.post_unexplored_include_out_of_network weights1.post_video
        weights1.grok_analyze weights1.completion
        weights1.completion_min_video_duration_ms weights1.not_interested
        weights1.block_author weights1.mute_author weights1.report
        weights1.not_dwelled weights1.cont_dwell_time
        weights1.cont_click_dwell_time weights1.video_continuation
        weights1.user_video_continuation weights1.profile_visit_secs
        weights1.min_video_duration_ms
        weights1.enable_quoted_vqv_duration_check
        weights1.bidirectional_follow_reply_weight_boost
        weights1.bidirectional_follow_dwell_weight_boost
        weights1.enable_author_diversity weights1.author_diversity_decay
        weights1.author_diversity_floor
        weights1.oon_rescore_in_network_replies_retweets
        weights1.multiplier_pre_offset weights1.multiplicative
        weights1.not_dwelled_power_exponent weights1.not_dwelled_power_offset
        weights1.engage_bias ctx candidates adjusted multipliers
        (alloc.vec.Vec.new R) 0#usize
    ok { weighted, scores }

theorem runRepaired_spec (cands : Slice (CandidateScoringInputs R))
    (hF : ∀ c ∈ cands.val, fuse_heads I w c = ok (F c))
    (hB : ∀ x b, add_exploration_bonus I x b w = ok (B x b))
    (hpre : w.multiplier_pre_offset = false)
    (ho : ctx.oon_factors = none) (hin : ctx.in_network_factors = none)
    (hu : ∀ s, L.mul s L.one = s) (hn : cands.length ≤ U32.max) :
    runRepaired I w ctx cands ⦃ r =>
      r.weighted.val = cands.val.map (weightedOf w F) ∧
      ∃ lift, LiftOf cands.val lift ∧
        r.scores.val = repairedValueScores L w ctx cands.val F B lift ⦄ := by
  unfold runRepaired
  rw [ite_eq_right (by simp [hpre])]
  step with weighted_loop_spec w F cands hF (alloc.vec.Vec.new R) 0#usize
    (by simp) (by simp [alloc.vec.Vec.new])
  subst weights1_post
  have hwl : weighted.length = cands.length := by
    simp [alloc.vec.Vec.length, weights1_post1]
  step with base_loop_spec weights1 B hB cands weighted (alloc.vec.Vec.new R) 0#usize
    (by simp) (by simp) (by simp [alloc.vec.Vec.new])
  have hbl : base.val.length = cands.val.length := by
    rw [base_post, baseOf, List.length_map, List.length_zip]; scalar_tac
  step with apply_cold_start_decisions_spec L (alloc.vec.Vec.deref base) cands
    (by simp [alloc.vec.Vec.deref, Slice.length, hbl])
  have hlift : LiftOf cands.val lift := adjusted_post
  have hadj := adjusted_post1
  have hal : adjusted.val.length = cands.val.length := by
    rw [hadj, coldStart_length]; simpa [alloc.vec.Vec.deref] using hbl
  step with keySlice_spec L weights1 ctx ho hin hu cands adjusted
  have hlen : ordering.length = cands.length := by
    rw [Slice.length, ordering_post, effectiveKeys]
    split
    · exact keys_length L weights1 ctx _ _ hal
    · exact hal
  step with post_fusion_multipliers_spec L weights1 ctx cands ordering hlen hn
  step with final_loop_spec L weights1 ctx ho hin cands adjusted multipliers (alloc.vec.Vec.new R)
    0#usize (by simp) (by simp) (by simp) (by simp [alloc.vec.Vec.new])
  refine ⟨weights1_post1, lift, hlift, ?_⟩
  rw [scores_post, multipliers_post, ordering_post]
  cases hd : weights1.enable_author_diversity <;>
    simp only [repairedValueScores, patched, scoreWith, effectiveKeys, divs, hd,
      Bool.false_eq_true, ↓reduceIte, ids, adjOf, alloc.vec.Vec.deref, hadj,
      base_post, weights1_post1, Slice.from_val]

end ReplyParadox.Generic
