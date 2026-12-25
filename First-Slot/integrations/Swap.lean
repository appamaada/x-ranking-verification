import Generic

/-!
# Swap only two diversity factors per affected author

As in Generic.lean, the weighted, bonus, cold-start, published multiplier
and final-scoring loops are Asher Feldman's original Aeneas extractions.
The intervening key calculation and swap are hand-written Lean. The long
argument lists and composition proof adapt ValueModel/Funs.lean and
ValueModel/Batch.lean from x-formalize (Apache-2.0).

The refinement below concerns this executable Lean composition. It does
not certify a separately compiled Rust patch. The composition handles
class scores in its key traversal, but the refinement proof is scoped to
the post-offset path with neither class factor active.
-/

open Aeneas Aeneas.Std Result WP value_model
open ReplyParadox.Generic

namespace ReplyParadox.Swap

variable {R : Type} {I : Real R} (L : Laws I) (w : ValueModelWeights R)
  (ctx : QueryScoringContext R) (cs : List (CandidateScoringInputs R))
  (adj : List R)

/-- First position of an author in a best-first stable index order. -/
def leader (authors : List U64) (ord : List Nat) (a : U64) : Nat :=
  ord.getD (ord.findIdx (fun i => decide (authors.getD i 0#u64 = a))) 0

def exchange (p q i : Nat) : Nat :=
  if i = p then q else if i = q then p else i

/-- Only a strict improvement authorizes a transfer. In particular a
different tie order on the individual keys cannot by itself trigger one. -/
def donor (lt : R → R → Bool) (ks : List R) (p q i : Nat) : Nat :=
  match ks[p]?, ks[q]? with
  | some x, some y => if lt x y then exchange p q i else i
  | _, _ => i

theorem donor_involution (lt : R → R → Bool) (ks : List R) (p q i : Nat) :
    donor lt ks p q (donor lt ks p q i) = i := by
  unfold donor
  cases ks[p]? <;> cases ks[q]? <;> simp [exchange]
  split_ifs <;> grind

theorem untouched (lt : R → R → Bool) (ks : List R) {p q i : Nat}
    (hp : i ≠ p) (hq : i ≠ q) : donor lt ks p q i = i := by
  unfold donor
  cases ks[p]? <;> cases ks[q]? <;> simp [exchange, hp, hq]

def source (lt : R → R → Bool) (authors : List U64) (ks : List R)
    (baseOrder keyOrder : List Nat) (i : Nat) : Nat :=
  let a := authors.getD i 0#u64
  donor lt ks (leader authors baseOrder a) (leader authors keyOrder a) i

def swapMultipliers (lt : R → R → Bool) (enabled : Bool) (authors : List U64)
    (base ks : List R) (ms : List (PostFusionMultiplier R)) : List (PostFusionMultiplier R) :=
  if enabled then
    let baseOrder := insSort lt base
    let keyOrder := insSort lt ks
    ms.zipIdx.map fun (m,i) =>
      let j := source lt authors ks baseOrder keyOrder i
      { m with author_diversity := (ms.getD j m).author_diversity }
  else ms

theorem swap_length (lt : R → R → Bool) (enabled : Bool) (authors : List U64)
    (base ks : List R) (ms : List (PostFusionMultiplier R)) :
    (swapMultipliers lt enabled authors base ks ms).length = ms.length := by
  cases enabled <;> simp [swapMultipliers]

/-- Every post retains its own network factor. -/
theorem network_unchanged (lt : R → R → Bool) (enabled : Bool) (authors : List U64)
    (base ks : List R) (ms : List (PostFusionMultiplier R)) :
    (swapMultipliers lt enabled authors base ks ms).map (·.oon) = ms.map (·.oon) := by
  cases enabled
  · rfl
  · simp only [swapMultipliers, ite_true, List.map_map]
    change ms.zipIdx.map (PostFusionMultiplier.oon ∘ Prod.fst) = _
    rw [← List.map_map, List.zipIdx_map_fst]

/-- The non-success case is unreachable under the upstream `Laws.lt_eq`. -/
def runLt (I : Real R) (x y : R) : Bool :=
  match I.corecmpPartialOrdInst.lt x y |>.match with
  | .ok b => b
  | _ => false

theorem runLt_eq : runLt I = L.ltb := by
  funext x y
  simp only [runLt, L.lt_eq]
  rfl

def swapVec (I : Real R) (enabled : Bool) (authors : List U64) (base ks : List R)
    (ms : alloc.vec.Vec (PostFusionMultiplier R)) : alloc.vec.Vec (PostFusionMultiplier R) :=
  alloc.vec.Vec.from (swapMultipliers (runLt I) enabled authors base ks ms.val)
    (by rw [swap_length]; scalar_tac)

theorem swapVec_val (enabled : Bool) (authors : List U64) (base ks : List R)
    (ms : alloc.vec.Vec (PostFusionMultiplier R)) :
    (swapVec I enabled authors base ks ms).val =
      swapMultipliers L.ltb enabled authors base ks ms.val := by
  rw [swapVec, alloc.vec.Vec.from_val, runLt_eq L]

def swappedScores : List R :=
  let original := mults L w ctx cs (divs L w (ids cs) adj)
  let ms := swapMultipliers L.ltb w.enable_author_diversity (ids cs)
    adj (effectiveKeys L w ctx cs adj) original
  finalOf L adj ms cs

variable (F : CandidateScoringInputs R → R) (B : R → R → R) (lift : Option (Nat × Nat))

def swapValueScores : List R := swappedScores L w ctx cs (adjOf L w F B cs lift)

/-- Same signature as the extracted `compute_value_scores`. On the
pre-offset path the upstream scorer is called unmodified. -/
def runSwap (I : Real R) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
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
    let published ← post_fusion_multipliers I weights1 ctx candidates (alloc.vec.Vec.deref adjusted)
    let ordering ← keySlice I weights1 ctx candidates adjusted
    let multipliers := swapVec I weights1.enable_author_diversity (ids candidates.val)
      adjusted.val ordering.val published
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

theorem runSwap_spec (cands : Slice (CandidateScoringInputs R))
    (hF : ∀ c ∈ cands.val, fuse_heads I w c = ok (F c))
    (hB : ∀ x b, add_exploration_bonus I x b w = ok (B x b))
    (hpre : w.multiplier_pre_offset = false)
    (ho : ctx.oon_factors = none) (hin : ctx.in_network_factors = none)
    (hu : ∀ s, L.mul s L.one = s) (hn : cands.length ≤ U32.max) :
    runSwap I w ctx cands ⦃ r =>
      r.weighted.val = cands.val.map (weightedOf w F) ∧
      ∃ lift, LiftOf cands.val lift ∧
        r.scores.val = swapValueScores L w ctx cands.val F B lift ⦄ := by
  unfold runSwap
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
  step with post_fusion_multipliers_spec L weights1 ctx cands (alloc.vec.Vec.deref adjusted)
    (by simp [alloc.vec.Vec.deref, Slice.length, hal]) hn
  step with keySlice_spec L weights1 ctx ho hin hu cands adjusted
  step with final_loop_spec L weights1 ctx ho hin cands adjusted
    (swapVec I weights1.enable_author_diversity (ids cands.val) adjusted.val ordering.val published)
    (alloc.vec.Vec.new R) 0#usize (by simp) (by simp) (by simp) (by simp [alloc.vec.Vec.new])
  refine ⟨weights1_post1, lift, hlift, ?_⟩
  rw [scores_post, swapVec_val L, published_post, ordering_post]
  simp only [swapValueScores, swappedScores, ids, adjOf, alloc.vec.Vec.deref, hadj,
    base_post, weights1_post1, Slice.from_val]

/-! ## Validity of the diversity reassignment -/

theorem leader_valid (authors : List U64) (ord : List Nat)
    (ho : ord.Perm (List.range authors.length)) (i : Nat) (hi : i < authors.length) :
    let a := authors.getD i 0#u64
    let j := leader authors ord a
    j < authors.length ∧ authors.getD j 0#u64 = a := by
  let a := authors.getD i 0#u64
  let test := fun k => decide (authors.getD k 0#u64 = a)
  have hr : ord.findIdx test < ord.length := by
    exact List.findIdx_lt_length.mpr ⟨i, ho.mem_iff.mpr (List.mem_range.mpr hi),
      decide_eq_true rfl⟩
  have hh := (List.findIdx_eq (p := test) hr).mp rfl
  change ord.getD (ord.findIdx test) 0 < authors.length ∧
    authors.getD (ord.getD (ord.findIdx test) 0) 0#u64 = a
  have found : ord.getD (ord.findIdx test) 0 = ord[ord.findIdx test] := by
    simp [List.getD_eq_getElem?_getD, hr]
  rw [found]
  exact ⟨List.mem_range.mp (ho.mem_iff.mp (List.getElem_mem hr)), of_decide_eq_true hh.1⟩

theorem donor_cases (lt : R → R → Bool) (ks : List R) (p q i : Nat) :
    donor lt ks p q i = i ∨ donor lt ks p q i = p ∨ donor lt ks p q i = q := by
  unfold donor
  cases ks[p]? <;> cases ks[q]? <;> simp [exchange]
  split_ifs <;> grind

/-- Each source index exists, belongs to the same author, and maps back to
the receiving index. Thus every author's diversity factors are permuted
without duplication, including when the two orders disagree on ties. -/
theorem source_involution (lt : R → R → Bool) (authors : List U64) (base ks : List R)
    (hb : base.length = authors.length) (hk : ks.length = authors.length)
    (i : Nat) (hi : i < authors.length) :
    let f := source lt authors ks (insSort lt base) (insSort lt ks)
    f i < authors.length ∧ authors.getD (f i) 0#u64 = authors.getD i 0#u64 ∧ f (f i) = i := by
  let os := insSort lt base
  let ok' := insSort lt ks
  let f := source lt authors ks os ok'
  let a := authors.getD i 0#u64
  have hp := leader_valid authors os (hb ▸ insSort_perm lt base) i hi
  have hq := leader_valid authors ok' (hk ▸ insSort_perm lt ks) i hi
  have valid : f i < authors.length ∧ authors.getD (f i) 0#u64 = a := by
    rcases donor_cases lt ks (leader authors os a) (leader authors ok' a) i with h | h | h
    · change f i = i at h
      rw [h]; exact ⟨hi, rfl⟩
    · change f i = leader authors os a at h
      rw [h]; exact hp
    · change f i = leader authors ok' a at h
      rw [h]; exact hq
  refine ⟨valid.1, valid.2, ?_⟩
  change donor lt ks (leader authors os (authors.getD (f i) 0#u64))
    (leader authors ok' (authors.getD (f i) 0#u64)) (f i) = i
  rw [valid.2]
  exact donor_involution lt ks (leader authors os a) (leader authors ok' a) i

/-- At each index the resulting diversity multiplier is precisely the one
at its source, so no out-of-range fallback is ever used. -/
theorem diversity_source (lt : R → R → Bool) (authors : List U64) (base ks : List R)
    (ms : List (PostFusionMultiplier R))
    (hb : base.length = authors.length) (hk : ks.length = authors.length)
    (hm : ms.length = authors.length) (i : Nat) (hi : i < authors.length) :
    let f := source lt authors ks (insSort lt base) (insSort lt ks)
    ((swapMultipliers lt true authors base ks ms).map (·.author_diversity))[i]? =
      (ms.map (·.author_diversity))[f i]? := by
  let f := source lt authors ks (insSort lt base) (insSort lt ks)
  have hfi : f i < ms.length := by
    rw [hm]; exact (source_involution lt authors base ks hb hk i hi).1
  have hzip : i < ms.zipIdx.length := by simp [hm, hi]
  simp only [swapMultipliers, ite_true, List.getElem?_map, List.getElem?_eq_getElem hzip,
    Option.map_some, List.getElem_zipIdx, Nat.zero_add, List.getD_eq_getElem?_getD]
  change some ((ms[f i]?.getD ms[i]).author_diversity) =
    Option.map PostFusionMultiplier.author_diversity ms[f i]?
  rw [List.getElem?_eq_getElem hfi]
  rfl

/-- The selected leader's score is maximal for this author. -/
theorem leader_top (authors : List U64) (ks : List R) (hk : ks.length = authors.length)
    (a : U64) (i : Nat) (hi : i < authors.length) (hia : authors.getD i 0#u64 = a) :
    L.le (ks.getD i L.zero) (ks.getD (leader authors (insSort L.ltb ks) a) L.zero) := by
  let ord := insSort L.ltb ks
  have perm : ord.Perm (List.range authors.length) := hk ▸ insSort_perm L.ltb ks
  let test := fun k => decide (authors.getD k 0#u64 = a)
  have hr : ord.findIdx test < ord.length := by
    exact List.findIdx_lt_length.mpr ⟨i, perm.mem_iff.mpr (List.mem_range.mpr hi),
      decide_eq_true hia⟩
  have hfirst : leader authors ord a = ord[ord.findIdx test] := by
    change ord.getD (ord.findIdx test) 0 = _
    simp [List.getD_eq_getElem?_getD, hr]
  rw [hfirst]
  obtain ⟨k, hki, rfl⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr (List.mem_range.mpr hi))
  have ge : ord.findIdx test ≤ k := by
    by_contra h
    have impossible := List.not_of_lt_findIdx (show k < ord.findIdx test by omega)
    rw [show test ord[k] = true from decide_eq_true hia] at impossible
    contradiction
  rcases Nat.eq_or_lt_of_le ge with he | hlt
  · subst k; exact L.le_refl _
  · exact List.pairwise_iff_getElem.mp (descending_ltb L ks L.zero) _ k hr hki hlt

/-- Of all this author's posts, one with maximal individual score receives
the published leader's multiplier. The previous leader keeps it on ties. -/
theorem first_goes_to_max (authors : List U64) (base ks : List R)
    (hb : base.length = authors.length) (hk : ks.length = authors.length)
    (i : Nat) (hi : i < authors.length) :
    let a := authors.getD i 0#u64
    let os := insSort L.ltb base
    let ok' := insSort L.ltb ks
    let p := leader authors os a
    let f := source L.ltb authors ks os ok'
    ∃ j < authors.length, authors.getD j 0#u64 = a ∧ f j = p ∧
      ∀ k < authors.length, authors.getD k 0#u64 = a →
        L.le (ks.getD k L.zero) (ks.getD j L.zero) := by
  let a := authors.getD i 0#u64
  let os := insSort L.ltb base
  let ok' := insSort L.ltb ks
  let p := leader authors os a
  let q := leader authors ok' a
  let f := source L.ltb authors ks os ok'
  have hp : p < authors.length ∧ authors.getD p 0#u64 = a :=
    leader_valid authors os (hb ▸ insSort_perm L.ltb base) i hi
  have hq : q < authors.length ∧ authors.getD q 0#u64 = a :=
    leader_valid authors ok' (hk ▸ insSort_perm L.ltb ks) i hi
  have pk : p < ks.length := by rw [hk]; exact hp.1
  have qk : q < ks.length := by rw [hk]; exact hq.1
  have fp : f p = if L.ltb ks[p] ks[q] then q else p := by
    unfold f source
    rw [hp.2]
    change donor L.ltb ks p q p = _
    simp [donor, List.getElem?_eq_getElem pk, List.getElem?_eq_getElem qk, exchange]
  have rev : f (f p) = p := (source_involution L.ltb authors base ks hb hk p hp.1).2.2
  have valid := source_involution L.ltb authors base ks hb hk p hp.1
  refine ⟨f p, valid.1, valid.2.1.trans hp.2, rev, ?_⟩
  intro k hk' hka
  have top : L.le (ks.getD k L.zero) (ks.getD q L.zero) := leader_top L authors ks hk a k hk' hka
  rw [fp]
  split
  · exact top
  · rename_i h
    apply L.le_trans top
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem pk,
      List.getElem?_eq_getElem qk, Option.getD_some]
    exact L.not_ltb_le _ _ (by simpa using h)

end ReplyParadox.Swap
