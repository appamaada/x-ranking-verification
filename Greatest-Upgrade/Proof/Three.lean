import Proof.Pointwise

/-!
Seven tweets suffice for an obstruction when the policy can choose its
display order. Both competing rules actually keep every author's displayed
score at least as high as in Thread Choice on every rational profile.
-/
namespace ThreadChoice.Three
open Monotone

/-- IDs in order AX, AY, BX, BY, BZ, CX, CZ. -/
def who (i : Nat) := if i < 2 then 0 else if i < 5 then 1 else 2
def thread (i : Nat) := if i < 5 then i - (if i < 2 then 0 else 2) else 2*(i-5)
def three : Batch := ⟨[0,1,2,3,4,5,6],who,thread,3⟩

def U : Page := [0,3,6]
def V : Page := [1,2,6]
def W : Page := [1,4,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem options : ∀ p ∈ tier three, p.Perm U ∨ p.Perm V ∨ p.Perm W := by
  decide +kernel

theorem feasible : U ∈ tier three ∧ V ∈ tier three ∧ W ∈ tier three := by
  refine ⟨?_,?_,?_⟩ <;> apply (tier_iff _ _).mpr <;> constructor
  all_goals first | exact fun _ h => h.1.2.1 |
    simp [Match,Valid,three,who,thread,U,V,W,List.cons_subset]

private theorem same_total (s : Score) {p q : Page} (h : p.Perm q) :
    totalScore s p = totalScore s q := by
  unfold totalScore
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap _ _ _ => simp only [List.map_cons,List.sum_cons]; grind
  | trans _ _ left right => exact left.trans right

private theorem eq_reps (s : Score) : select three s = reps three s := by
  have n : (reps three s).length = 3 := by
    rcases options _ (reps_tier three s) with h | h | h <;> exact h.length_eq
  rw [select,extra,n,show three.limit = 3 from rfl]
  simp

private theorem tc_tier (s : Score) : select three s ∈ tier three := by
  rw [eq_reps]; exact reps_tier _ _


def Trigger (s : Score) : Prop :=
  s 0 = s 1 ∧ ∀ i ∈ three.eligible, s i ≤ s 0

instance (s : Score) : Decidable (Trigger s) := by unfold Trigger; infer_instance

/-- Under the trigger A's tweet in X has top priority. Its thread
determines both remaining choices. -/
theorem baseline {s : Score} (hs : Trigger s) : (select three s).Perm U := by
  rw [eq_reps]
  have zero : 0 ∈ reps three s := by
    apply Classical.byContradiction
    intro no
    obtain ⟨x,hx,_,ahead0⟩ := reps_opt three s U feasible.1 0 (by decide) no
    have le := hs.2 x ((reps_match three s).1.1 hx)
    unfold ahead at ahead0
    grind
  rcases options _ (reps_tier three s) with h | h | h
  · exact h
  all_goals have := h.subset zero; simp [V,W] at this

/-- Outside the trigger, use the baseline's set in fixed author order. -/
def normal (s : Score) :=
  if 0 ∈ select three s then U else if 2 ∈ select three s then V else W

theorem normal_perm (s : Score) : (select three s).Perm (normal s) := by
  have check {p q : Page} (h : p.Perm q) (i : Nat) : i ∈ p ↔ i ∈ q := h.mem_iff
  unfold normal
  rcases options _ (tc_tier s) with h | h | h <;> simpa [check h,U,V,W] using h

/-- With A's tied top scores, move A to Y only if every other author
does at least as well. Choose which possible move to test in advance. -/
def branch (b : Bool) (s : Score) : Page :=
  if b then
    if s 3 ≤ s 4 ∧ s 6 ≤ s 5 then W else U
  else
    if s 3 ≤ s 2 then V else U

def rule (b : Bool) (s : Score) : Page := if Trigger s then branch b s else normal s

private theorem pages (b : Bool) (s : Score) :
    rule b s = U ∨ rule b s = V ∨ rule b s = W := by
  unfold rule branch normal
  grind

theorem rule_tier (b : Bool) (s : Score) : rule b s ∈ tier three := by
  rcases pages b s with e | e | e <;> rw [e]
  · exact feasible.1
  · exact feasible.2.1
  · exact feasible.2.2

theorem rule_order (b : Bool) (s : Score) :
    (rule b s).map three.author = [0,1,2] := by
  rcases pages b s with e | e | e <;> rw [e] <;> rfl

theorem no_loss (b : Bool) (s : Score) :
    totalScore s (select three s) ≤ totalScore s (rule b s) := by
  rw [rule]
  split
  · rename_i h
    rw [same_total s (baseline h)]
    have tie := h.1
    unfold branch
    split <;> split <;> simp [U,V,W,totalScore] <;> grind
  · rw [same_total s (normal_perm s)]
    exact Rat.le_refl

/-- Every author separately matches or improves their baseline score. -/
theorem individual (b : Bool) (s : Score) :
    ∀ x ∈ select three s, ∃ y ∈ rule b s, three.author y = three.author x ∧ s x ≤ s y := by
  intro x hx
  rw [rule]
  split
  · rename_i h
    have m := (baseline h).subset hx
    have tie := h.1
    simp [U] at m
    unfold branch
    split <;> split <;> rcases m with rfl | rfl | rfl <;>
      simp [U,V,W,three,who] <;> grind
  · exact ⟨x,(normal_perm s).subset hx,rfl,Rat.le_refl⟩


private theorem every_id {i : Nat} (hi : i ∈ three.eligible) :
    ∃ ys ∈ tier three, i ∈ ys := by
  by_cases u : i ∈ U
  · exact ⟨U,feasible.1,u⟩
  by_cases v : i ∈ V
  · exact ⟨V,feasible.2.1,v⟩
  exact ⟨W,feasible.2.2,by simp [three,U,V,W] at *; grind⟩

private theorem covers_score (s : Score) {i : Nat} (hi : i ∈ three.eligible) :
    ∃ j ∈ select three s, s i ≤ s j := by
  rw [eq_reps]
  by_cases mem : i ∈ reps three s
  · exact ⟨i,mem,Rat.le_refl⟩
  obtain ⟨ys,hy,inside⟩ := every_id hi
  obtain ⟨j,hj,_,le⟩ := reps_opt three s ys hy i inside mem
  unfold ahead at le
  exact ⟨j,hj,by grind⟩

/-- On exiting the trigger, some tweet of the improving author has
strictly exceeded the entire old pool. Every other author stayed fixed. -/
private theorem exit_trigger {s t : Score} {a : Nat} (hs : Trigger s) (ht : ¬ Trigger t)
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, three.author i ≠ a → t i = s i) :
    ∃ y ∈ select three t, three.author y = a ∧ s 0 < t y := by
  have high : ∃ i ∈ three.eligible, s 0 < t i := by
    apply Classical.byContradiction
    intro no
    have le : ∀ i ∈ three.eligible, t i ≤ s 0 := by
      intro i hi
      have n : ¬ s 0 < t i := fun e => no ⟨i,hi,e⟩
      grind
    have z := le 0 (by decide)
    have o := le 1 (by decide)
    have l := inc 0
    have r := inc 1
    have tie := hs.1
    exact ht ⟨by grind,fun i hi => Rat.le_trans (le i hi) l⟩
  obtain ⟨i,hi,lt⟩ := high
  obtain ⟨y,hy,yt⟩ := covers_score t hi
  refine ⟨y,hy,?_,by grind⟩
  apply Classical.byContradiction
  intro ne
  have eq := fixed y ne
  have le := hs.2 y ((valid three t).1 hy)
  grind

/-- This predicate compares only the improving author's own tweets. -/
private def Keeps (s t : Score) (a : Nat) (p q : Page) :=
  ∀ x ∈ p, three.author x = a → ∃ y ∈ q, three.author y = a ∧ s x ≤ t y

set_option maxHeartbeats 1500000 in
private theorem inside_trigger (b : Bool) {s t : Score} {a : Nat}
    (hs : Trigger s) (ht : Trigger t) (inc : ∀ i, s i ≤ t i)
    (fixed : ∀ i, three.author i ≠ a → t i = s i) :
    Keeps s t a (branch b s) (branch b t) := by
  have h0 := inc 0
  have h1 := inc 1
  have h2 := inc 2
  have h3 := inc 3
  have h4 := inc 4
  have h5 := inc 5
  have h6 := inc 6
  have f3 := fixed 3
  have f4 := fixed 4
  have f5 := fixed 5
  have f6 := fixed 6
  have eqs := hs.1
  have eqt := ht.1
  clear inc fixed hs ht
  simp [three,who] at f3 f4 f5 f6
  cases b <;> simp only [branch,Bool.false_eq_true,↓reduceIte] <;>
    split <;> split <;> simp [Keeps,U,V,W,three,who] <;> grind

private theorem keeps (b : Bool) {s t : Score} {a : Nat}
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, three.author i ≠ a → t i = s i) :
    Keeps s t a (rule b s) (rule b t) := by
  by_cases hs : Trigger s
  · by_cases ht : Trigger t
    · simpa only [rule,hs,ht,↓reduceIte] using inside_trigger b hs ht inc fixed
    obtain ⟨y,hy,ay,up⟩ := exit_trigger hs ht inc fixed
    obtain ⟨z,hz,az,hz'⟩ := individual b t y hy
    intro x hx _
    have le := hs.2 x (((tier_iff _ _).mp (rule_tier b s)).1.1.1 hx)
    exact ⟨z,hz,az.trans ay,by grind⟩
  · intro x hx ax
    rw [rule,ite_eq_right hs] at hx
    have old := (normal_perm s).symm.subset hx
    have was : shown three s a := List.mem_map.mpr ⟨x,old,ax⟩
    obtain ⟨_,_,y,hy,ay,_,up⟩ := improves three s t a inc fixed was
    obtain ⟨z,hz,az,hz'⟩ := individual b t y hy
    exact ⟨z,hz,az.trans ay,Rat.le_trans (up x old ax) hz'⟩


abbrev Policy := Score → Page

def Safe (f : Policy) : Prop :=
  (∀ s, Valid three (f s) ∧ ∀ p, Valid three p →
    p.length ≤ (f s).length ∧ ∀ k, distinct three p k ≤ distinct three (f s) k) ∧
  (∀ s t a, (∀ i, s i ≤ t i) → (∀ i, three.author i ≠ a → t i = s i) →
    a ∈ (f s).map three.author →
    a ∈ (f t).map three.author ∧
    1 + ((f t).map three.author).idxOf a ≤ 1 + ((f s).map three.author).idxOf a ∧
    ∃ y ∈ f t, three.author y = a ∧
      (∀ z ∈ f t, three.author z = a → t z ≤ t y) ∧
      (∀ z ∈ f s, three.author z = a → s z ≤ t y))

private theorem unique (b : Bool) (s : Score) :
    ∀ x ∈ rule b s, ∀ y ∈ rule b s, three.author x = three.author y → x = y := by
  rcases pages b s with e | e | e <;> rw [e] <;> decide

theorem rule_safe (b : Bool) : Safe (rule b) := by
  constructor
  · intro s
    have m := ((tier_iff _ _).mp (rule_tier b s)).1
    refine ⟨m.1,?_⟩
    intro q v
    have cap : q.length ≤ 3 := v.2.1
    have len : (rule b s).length = 3 := by
      simpa using congrArg List.length (rule_order b s)
    refine ⟨by omega,?_⟩
    intro k
    have nd := ((List.take_sublist k (rule b s)).map _).nodup m.2
    rw [distinct,distinct,firsts_id nd,List.length_take,len]
    have := (firsts_sub three.author (q.take k)).length_le
    rw [List.length_take] at this
    omega
  · intro s t a inc stay was
    obtain ⟨x,hx,ax⟩ := List.mem_map.mp was
    obtain ⟨y,hy,ay,up⟩ := keeps b inc stay x hx ax
    refine ⟨List.mem_map.mpr ⟨y,hy,ay⟩,by simp only [rule_order,Nat.le_refl],y,hy,ay,?_,?_⟩
    · intro z hz az
      rw [unique b t z hz y hy (az.trans ay.symm)]
      exact Rat.le_refl
    · intro z hz az
      rw [unique b s z hz x hx (az.trans ax.symm)]
      exact up

/-- An upgrade beats or ties Thread Choice in total and for each individual
author at every profile. We include fixed author order for the two witnesses. -/
def Upgrade (f : Policy) :=
  Safe f ∧ (∀ s, (f s).map three.author = [0,1,2]) ∧
  (∀ s, totalScore s (select three s) ≤ totalScore s (f s)) ∧
  (∀ s, ∀ x ∈ select three s, ∃ y ∈ f s, three.author y = three.author x ∧ s x ≤ s y)

theorem upgrades (b : Bool) : Upgrade (rule b) :=
  ⟨rule_safe b,rule_order b,no_loss b,individual b⟩

def before : Score
  | 0 | 1 => 20
  | 2 => 10
  | 4 => 1
  | 5 => 9
  | 6 => 2
  | _ => 0

def after : Score := fun i => if i = 4 then 4 else before i

def NN (s : Score) := ∀ i ∈ three.eligible, 0 ≤ s i

theorem inputs : NN before ∧ NN after ∧ (∀ i, before i ≤ after i) ∧
    (∀ i, three.author i ≠ 1 → after i = before i) := by
  refine ⟨by unfold NN; decide +kernel,by unfold NN; decide +kernel,?_,?_⟩
  · intro i
    by_cases h : i = 4
    · subst i; decide +kernel
    · rw [after,ite_eq_right h]; exact Rat.le_refl
  · intro i hi
    have ne : i ≠ 4 := fun e => hi (e ▸ (show three.author 4 = 1 by decide))
    exact ite_eq_right ne

theorem totals :
    totalScore before (select three before) = 22 ∧
    totalScore after (select three after) = 22 ∧
    totalScore before (rule false before) = 32 ∧ totalScore before (rule true before) = 30 ∧
    totalScore after (rule false after) = 32 ∧ totalScore after (rule true after) = 33 := by
  have b : Trigger before := by decide +kernel
  have a : Trigger after := by decide +kernel
  rw [same_total _ (baseline b),same_total _ (baseline a)]
  simp only [rule,a,b,↓reduceIte]
  decide +kernel

/-- Even a rival that need satisfy the original guarantees only on the
two nonnegative witness profiles must accept the loss on one of them. -/
theorem incompatible {p q : Page} (hp : p ∈ tier three) (hq : q ∈ tier three)
    (keep : ∀ i ∈ p, three.author i = 1 →
      ∃ j ∈ q, three.author j = 1 ∧ before i ≤ after j)
    (win : 32 ≤ totalScore before p) (win' : 33 ≤ totalScore after q) : False := by
  have pv : p.Perm V := by
    rcases options _ hp with h | h | h
    · rw [same_total before h] at win
      exact (show ¬ (32 : Rat) ≤ totalScore before U by decide +kernel) win |>.elim
    · exact h
    · rw [same_total before h] at win
      exact (show ¬ (32 : Rat) ≤ totalScore before W by decide +kernel) win |>.elim
  have qw : q.Perm W := by
    rcases options _ hq with h | h | h
    · rw [same_total after h] at win'
      exact (show ¬ (33 : Rat) ≤ totalScore after U by decide +kernel) win' |>.elim
    · rw [same_total after h] at win'
      exact (show ¬ (33 : Rat) ≤ totalScore after V by decide +kernel) win' |>.elim
    · exact h
  obtain ⟨j,hj,aj,le⟩ := keep 2 (pv.symm.subset (by decide)) rfl
  have impossible : ∀ j ∈ W, three.author j = 1 → ¬ before 2 ≤ after j := by decide +kernel
  exact impossible j (qw.subset hj) aj le

private theorem safe_tier {f : Policy} (h : Safe f) (s : Score) : f s ∈ tier three := by
  have v := h.1 s
  have coverage := (v.2 _ ((tier_iff _ _).mp feasible.1).1.1).2 3
  have cap : (f s).length ≤ 3 := v.1.2.1
  rw [show distinct three U 3 = 3 by decide,distinct,
    List.take_of_length_le cap] at coverage
  have eq := (firsts_sub three.author (f s)).eq_of_length_le (Nat.le_trans cap coverage)
  have unique' := firsts_unique three.author (f s)
  rw [eq] at unique' coverage
  exact (tier_iff _ _).mpr ⟨⟨v.1,unique'⟩,fun _ m => Nat.le_trans m.1.2.1 coverage⟩

/-- No safe policy, even with arbitrary display order and no baseline
constraint on itself, can attain both competition targets. -/
theorem no_greatest :
    ¬ ∃ f : Policy, Safe f ∧ ∀ g : Policy, Upgrade g → ∀ s, NN s →
      totalScore s (g s) ≤ totalScore s (f s) := by
  rintro ⟨f,hf,best⟩
  have win := best _ (upgrades false) before inputs.1
  have win' := best _ (upgrades true) after inputs.2.1
  rw [totals.2.2.1] at win
  rw [totals.2.2.2.2.2] at win'
  refine incompatible (safe_tier hf _) (safe_tier hf _) ?_ win win'
  intro i hi ai
  have was : 1 ∈ (f before).map three.author := List.mem_map.mpr ⟨i,hi,ai⟩
  obtain ⟨_,_,j,hj,aj,_,up⟩ := hf.2 before after 1 inputs.2.2.1 inputs.2.2.2 was
  exact ⟨j,hj,aj,up i hi ai⟩

end ThreadChoice.Three

