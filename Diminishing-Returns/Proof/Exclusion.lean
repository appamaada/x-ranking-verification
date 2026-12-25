import Std

/-! A maximum-utility page with monotone visibility and first position.

Pages have fixed, unique natural-number IDs. Feasibility is encoded by
the input list of IDs. A lower page ID wins equal utilities. For each
author, compute the best key obtainable on a page excluding that author.
Display one representative per winning author in increasing order of these
keys, breaking remaining ties by lower author ID. Put extra tweets after
the representatives. This theorem concerns the representatives only.

The only assumptions about changing the score profile are that each
feasible page weakly gains and pages excluding the improving author are
unchanged. No strictness or positivity assumption is needed on utilities.
-/

namespace Diminishing.Exclusion

abbrev Has := Nat → Nat → Bool   -- page ID, author ID
abbrev Score := Nat → Rat       -- utility indexed by page ID
abbrev Key := Option (Rat × Nat) -- none is below every feasible key

def Leq : Key → Key → Prop
  | none, _ => True
  | some _, none => False
  | some (s,i), some (t,j) => s < t ∨ (s = t ∧ j ≤ i)

instance (x y : Key) : Decidable (Leq x y) := by
  unfold Leq
  split <;> infer_instance

theorem refl (x : Key) : Leq x x := by
  cases x <;> simp [Leq]

theorem total (x y : Key) : Leq x y ∨ Leq y x := by
  cases x <;> cases y <;> simp [Leq] <;> grind

theorem trans {x y z : Key} (xy : Leq x y) (yz : Leq y z) : Leq x z := by
  cases x <;> cases y <;> cases z <;> simp [Leq] at * <;> grind

theorem antisymm {x y : Key} (xy : Leq x y) (yx : Leq y x) : x = y := by
  cases x <;> cases y <;> simp [Leq] at * <;> grind

def key (s : Score) (p : Nat) : Key := some (s p, p)

def best (s : Score) : List Nat → Key
  | [] => none
  | p :: ps =>
    let k := best s ps
    if Leq (key s p) k then k else key s p

theorem best_ub (s : Score) {ps : List Nat} {q : Nat} (hq : q ∈ ps) :
    Leq (key s q) (best s ps) := by
  induction ps with
  | nil => simp at hq
  | cons p ps ih =>
    simp only [best]
    split <;> rename_i h
    · rcases List.mem_cons.mp hq with rfl | m
      · exact h
      · exact ih m
    · rcases List.mem_cons.mp hq with rfl | m
      · exact refl _
      · exact trans (ih m) ((total _ _).resolve_left h)

theorem best_mem (s : Score) (ps : List Nat) :
    best s ps = none ∨ ∃ p ∈ ps, best s ps = key s p := by
  induction ps with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    simp only [best]
    split
    · rcases ih with h | ⟨q,m,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ m, h⟩
    · exact Or.inr ⟨p,List.mem_cons_self,rfl⟩

theorem best_le {s : Score} {ps : List Nat} {k : Key}
    (h : ∀ p ∈ ps, Leq (key s p) k) : Leq (best s ps) k := by
  rcases best_mem s ps with e | ⟨p,m,e⟩
  · rw [e]; exact True.intro
  · rw [e]; exact h p m

theorem best_mono {s t : Score} {ps : List Nat}
    (up : ∀ p ∈ ps, s p ≤ t p) : Leq (best s ps) (best t ps) := by
  apply best_le
  intro p m
  have hp := up p m
  exact trans (y := key t p) (by simp [key, Leq]; grind) (best_ub t m)

/-- The chosen page is feasible, is a utility maximum and wins ties by lower ID. -/
theorem optimal (s : Score) (ps : List Nat) (ne : ps ≠ []) :
    ∃ p ∈ ps, best s ps = key s p ∧
      ∀ q ∈ ps, s q ≤ s p ∧ (s q = s p → p ≤ q) := by
  rcases best_mem s ps with e | ⟨p,m,e⟩
  · obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil ps ne
    have := best_ub s hq
    simp [e, key, Leq] at this
  · refine ⟨p,m,e,?_⟩
    intro q hq
    have := best_ub s hq
    simp [e, key, Leq] at this
    grind

variable (has : Has) (ps : List Nat)

def without (s : Score) (a : Nat) : Key :=
  best s (ps.filter (fun p => !(has p a)))

def shown (s : Score) (a : Nat) : Bool :=
  match best s ps with
  | none => false
  | some (_,p) => has p a

/-- An author is displayed exactly when excluding them loses the winning key.
Page IDs in the key are essential when many pages have the same utility. -/
theorem shown_iff (s : Score) (a : Nat) :
    shown has ps s a = true ↔ ¬ Leq (best s ps) (without has ps s a) := by
  rcases best_mem s ps with e | ⟨p,m,e⟩
  · simp [shown, e, Leq]
  · have sub : Leq (without has ps s a) (best s ps) :=
      best_le (fun _ h => best_ub s (List.mem_filter.mp h).1)
    constructor
    · intro yes ge
      have eq := antisymm sub ge
      unfold without at eq
      rw [e] at eq
      simp only [shown,e,key] at yes
      rcases best_mem s (ps.filter (fun p => !(has p a))) with f | ⟨q,mq,f⟩
      · simp [eq,key] at f
      · have : p = q := by simpa [eq,key] using congrArg (Option.map Prod.snd) f
        subst q
        simp [yes] at mq
    · intro h
      simp only [shown,e,key]
      apply Decidable.byContradiction
      intro no
      apply h
      rw [e]
      exact best_ub s (by simp [m,no])

def Improves (s t : Score) (a : Nat) : Prop :=
  (∀ p ∈ ps, s p ≤ t p) ∧ (∀ p ∈ ps, has p a = false → s p = t p)

variable {has ps} {s t : Score} {a b : Nat}

theorem excluding_same (up : Improves has ps s t a) :
    without has ps s a = without has ps t a := by
  apply antisymm
  · exact best_mono fun p m => up.1 p (List.mem_filter.mp m).1
  · refine best_mono (fun p m => ?_)
    simp at m
    rw [up.2 p m.1 m.2]; exact Rat.le_refl

theorem excluding_mono (up : Improves has ps s t a) (b : Nat) :
    Leq (without has ps s b) (without has ps t b) :=
  best_mono fun p m => up.1 p (List.mem_filter.mp m).1

theorem visibility (up : Improves has ps s t a) (vis : shown has ps s a = true) :
    shown has ps t a = true := by
  rw [shown_iff, ← excluding_same up]
  exact fun h => (shown_iff has ps s a).mp vis (trans (best_mono up.1) h)

/-- Smaller exclusion key is earlier. Ties go to the smaller author ID. -/
def leads (f : Nat → Key) (x y : Nat) : Bool :=
  decide (Leq (f x) (f y) ∧ (Leq (f y) (f x) → x ≤ y))

theorem leads_trans (f : Nat → Key) (x y z : Nat)
    (xy : leads f x y = true) (yz : leads f y z = true) : leads f x z = true := by
  simp only [leads,decide_eq_true_eq] at *
  exact ⟨trans xy.1 yz.1, fun h =>
    Nat.le_trans (xy.2 (trans yz.1 h)) (yz.2 (trans h xy.1))⟩

theorem leads_total (f : Nat → Key) (x y : Nat) :
    (leads f x y || leads f y x) = true := by
  have := total (f x) (f y)
  simp only [leads,Bool.or_eq_true,decide_eq_true_eq]
  grind

theorem leads_antisymm (f : Nat → Key) {x y : Nat}
    (xy : leads f x y = true) (yx : leads f y x = true) : x = y := by
  simp only [leads,decide_eq_true_eq] at *
  exact Nat.le_antisymm (xy.2 yx.1) (yx.2 xy.1)

/-- Every rival now strictly ahead of the improving author was already
strictly ahead and was visible, even if the winning page has changed. -/
theorem ahead (up : Improves has ps s t a) (vis : shown has ps s a = true)
    (earlier : leads (without has ps t) a b = false) :
    shown has ps s b = true ∧ leads (without has ps s) a b = false := by
  let f := without has ps s
  let g := without has ps t
  have ga : g a = f a := (excluding_same up).symm
  have gb : Leq (f b) (g b) := excluding_mono up b
  have h : Leq (g b) (g a) := by
    have := leads_total g a b
    change leads g a b = false at earlier
    rw [earlier] at this
    simp [leads] at this
    exact this.1
  constructor
  · rw [shown_iff]
    intro h'
    apply (shown_iff has ps s a).mp vis
    rw [ga] at h
    exact trans h' (trans gb h)
  · change leads f a b = false
    change leads g a b = false at earlier
    simp only [leads,decide_eq_false_iff_not,ga] at *
    exact fun e => earlier ⟨trans e.1 gb,fun ba => e.2 (trans gb ba)⟩

/-- All authors must occur once in the author universe to represent the
whole winning page. The theorem below even applies to a fixed sublist. -/
def order (has : Has) (ps authors : List Nat) (s : Score) : List Nat :=
  (authors.filter (shown has ps s)).mergeSort (leads (without has ps s))

theorem mem_order {authors : List Nat} :
    a ∈ order has ps authors s ↔ a ∈ authors ∧ shown has ps s a = true := by
  simp [order]

private theorem index_count (f : Nat → Key) (xs : List Nat) (nd : xs.Nodup)
    (mem : a ∈ xs) :
    (xs.mergeSort (leads f)).idxOf a =
      (xs.filter (fun b => !(leads f a b))).length := by
  let pred := fun b => !(leads f a b)
  have sort := List.pairwise_mergeSort (leads_trans f) (leads_total f) xs
  have perm := List.mergeSort_perm xs (leads f)
  have clean := perm.nodup_iff.mpr nd
  have same := (perm.filter pred).length_eq
  change _ = (xs.filter pred).length
  rw [← same]
  obtain ⟨left,right,eq⟩ := List.append_of_mem (List.mem_mergeSort.mpr mem :
    a ∈ xs.mergeSort (leads f))
  rw [eq] at sort clean ⊢
  have front := (List.pairwise_append.mp sort).2.2
  have back := (List.pairwise_cons.mp (List.pairwise_append.mp sort).2.1).1
  have distinct := (List.nodup_append.mp clean).2.2
  have keep : left.filter pred = left := by
    apply List.filter_eq_self.mpr
    intro b m
    simp only [pred,Bool.not_eq_true']
    cases e : leads f a b with
    | false => rfl
    | true => exact (distinct b m a List.mem_cons_self
        (leads_antisymm f (front b m a List.mem_cons_self) e)).elim
  have drop : (a :: right).filter pred = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b m
    rcases List.mem_cons.mp m with rfl | m
    · simp [pred,leads,refl]
    · simp [pred,back b m]
  have no : a ∉ left := fun m => distinct a m a List.mem_cons_self rfl
  rw [List.filter_append,keep,drop,List.append_nil]
  clear front back distinct sort clean eq keep same
  induction left with
  | nil => simp
  | cons b bs ih =>
    simp at no
    simp [List.idxOf_cons, Ne.symm no.1, ih no.2]

private theorem count_mono {p q : Nat → Bool}
    (imp : ∀ n, p n = true → q n = true) (xs : List Nat) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := imp x
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq] at * <;> omega

/-- The order is an actual list of displayed representatives. The zero-based
index of the improving author's representative cannot increase. -/
theorem protection (up : Improves has ps s t a) {authors : List Nat}
    (nd : authors.Nodup) (mem : a ∈ order has ps authors s) :
    a ∈ order has ps authors t ∧
    (order has ps authors t).idxOf a ≤ (order has ps authors s).idxOf a := by
  have old := mem_order.mp mem
  have new := visibility up old.2
  refine ⟨mem_order.mpr ⟨old.1,new⟩,?_⟩
  unfold order
  rw [index_count _ _ (nd.filter _) (List.mem_filter.mpr ⟨old.1,new⟩),
      index_count _ _ (nd.filter _) (List.mem_filter.mpr old),
      List.filter_filter,List.filter_filter]
  apply count_mono
  intro b h
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at *
  exact (ahead up old.2 h.1).symm

end Diminishing.Exclusion
