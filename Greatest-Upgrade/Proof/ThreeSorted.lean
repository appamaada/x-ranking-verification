import Proof.Three

/-!
Seven tweets still suffice with descending score order and tweet ID ties.
Every rival weakly improves each displayed author score as well as total.
-/
namespace ThreadChoice.Three.Sorted
open Monotone

structure Picks where
  a : Nat
  b : Nat
  c : Nat

def u : Picks := ⟨0,3,6⟩
def v : Picks := ⟨1,2,6⟩
def w : Picks := ⟨1,4,5⟩

/-- Only used when A's two tweets are tied for highest score. -/
def choose (q : Bool) (s : Score) : Picks :=
  if q then
    if s 2 < s 3 ∨ s 2 ≤ 5 then u
    else if s 6 ≤ s 3 ∨ 5 < s 4 ∨ (s 5 ≤ s 4 ∧ s 6 ≤ s 4) then v
    else if s 3 ≤ s 4 ∧ s 4 < s 5 ∧ s 6 ≤ s 5 then w
    else u
  else if s 3 ≤ s 2 then v else u

def showPage (s : Score) (p : Picks) :=
  if s p.c ≤ s p.b then [p.a,p.b,p.c] else [p.a,p.c,p.b]

def feed (q : Bool) (s : Score) : Page :=
  if Trigger s then showPage s (choose q s) else select three s

private theorem eq_reps (s : Score) : select three s = reps three s := by
  have n : (reps three s).length = 3 := by
    rcases options _ (reps_tier three s) with h | h | h <;> exact h.length_eq
  rw [select,extra,n,show three.limit = 3 from rfl]
  simp

private theorem cfg (q : Bool) (s : Score) :
    choose q s = u ∨ (choose q s = v ∧ s 3 ≤ s 2) ∨
      (choose q s = w ∧ s 3 ≤ s 4 ∧ s 6 ≤ s 5) := by
  unfold choose
  grind

private theorem shape (q : Bool) (s : Score) :
    choose q s = u ∨ choose q s = v ∨ choose q s = w := by
  have := cfg q s
  grind

theorem member (q : Bool) (s : Score) : feed q s ∈ tier three := by
  rw [feed]
  split
  · rcases shape q s with e|e|e <;> rw [e,showPage] <;> split
    · exact feasible.1
    · exact tier_perm (ys := U) (by decide) feasible.1
    · exact feasible.2.1
    · exact tier_perm (ys := V) (by decide) feasible.2.1
    · exact feasible.2.2
    · exact tier_perm (ys := W) (by decide) feasible.2.2
  · rw [eq_reps]; exact reps_tier _ _

theorem sorted (q : Bool) (s : Score) : (feed q s).Pairwise (ahead s) := by
  rw [feed]
  split
  · rename_i h
    simp [Trigger,three] at h
    rcases shape q s with e|e|e <;> rw [e,showPage] <;> split <;>
      simp [u,v,w,ahead] at * <;> grind
  · rw [eq_reps]; exact reps_sorted _ _

private theorem same_total (s : Score) {p r : Page} (h : p.Perm r) :
    totalScore s p = totalScore s r := by
  unfold totalScore
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap _ _ _ => simp only [List.map_cons,List.sum_cons]; grind
  | trans _ _ left right => exact left.trans right

theorem no_loss (q : Bool) (s : Score) :
    totalScore s (select three s) ≤ totalScore s (feed q s) := by
  rw [feed]
  split
  · rename_i hs
    have tie := hs.1
    rw [same_total _ (baseline hs)]
    rcases cfg q s with e | ⟨e,_⟩ | ⟨e,_,_⟩ <;> rw [e,showPage] <;>
      split <;> simp [u,v,w,U,totalScore] <;> grind
  · exact Rat.le_refl

theorem individual (q : Bool) (s : Score) :
    ∀ x ∈ select three s, ∃ y ∈ feed q s, three.author y = three.author x ∧ s x ≤ s y := by
  intro x hx
  rw [feed]
  split
  · rename_i hs
    have tie := hs.1
    have m := (baseline hs).subset hx
    simp [U] at m
    rcases cfg q s with e | ⟨e,_⟩ | ⟨e,_,_⟩ <;> rw [e,showPage] <;>
      split <;> rcases m with rfl | rfl | rfl <;> simp [u,v,w,three,who] <;> grind
  · exact ⟨x,hx,rfl,Rat.le_refl⟩

def bVal (q : Bool) (s : Score) := s (choose q s).b
def cVal (q : Bool) (s : Score) := s (choose q s).c

set_option maxHeartbeats 2400000 in
private theorem bOK (q : Bool) (s t : Score)
    (i2 : s 2 ≤ t 2) (i3 : s 3 ≤ t 3) (i4 : s 4 ≤ t 4)
    (e5 : t 5 = s 5) (e6 : t 6 = s 6) :
    bVal q s ≤ bVal q t ∧ (cVal q s ≤ bVal q s → cVal q t ≤ bVal q t) := by
  cases q <;> simp [bVal,cVal,choose,u,v,w] <;> grind

set_option maxHeartbeats 2400000 in
private theorem cOK (q : Bool) (s t : Score)
    (e2 : t 2 = s 2) (e3 : t 3 = s 3) (e4 : t 4 = s 4)
    (i5 : s 5 ≤ t 5) (i6 : s 6 ≤ t 6) :
    cVal q s ≤ cVal q t ∧ (bVal q s < cVal q s → bVal q t < cVal q t) := by
  cases q <;> simp [bVal,cVal,choose,u,v,w] <;> grind


def val (q : Bool) (s : Score) (a : Nat) :=
  if a = 0 then s 0 else if a = 1 then bVal q s else cVal q s

def pos (q : Bool) (s : Score) (a : Nat) :=
  if a = 0 then 0 else if cVal q s ≤ bVal q s then (if a = 1 then 1 else 2)
  else (if a = 1 then 2 else 1)

private theorem details (q : Bool) (s : Score) (h : Trigger s) :
    (∀ i ∈ feed q s, s i = val q s (three.author i)) ∧
    (∀ a, a < 3 → ((feed q s).map three.author).idxOf a = pos q s a) := by
  have tie := h.1
  constructor
  · simp only [feed,h,↓reduceIte,val,bVal,cVal]
    rcases shape q s with e|e|e <;> rw [e,showPage] <;> split <;>
      simp [u,v,w,three,who] <;> grind
  · intro a ha
    have choices : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    simp only [feed,h,↓reduceIte,pos,bVal,cVal]
    rcases shape q s with e|e|e <;> simp only [e,showPage] <;> split <;>
      rcases choices with rfl|rfl|rfl <;>
      simp [u,v,w,three,who,List.idxOf_cons] at * <;> grind

private theorem inside (q : Bool) (s t : Score) (a : Nat) (ha : a < 3)
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, three.author i ≠ a → t i = s i) :
    val q s a ≤ val q t a ∧ pos q t a ≤ pos q s a := by
  have choices : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases choices with rfl | rfl | rfl
  · simpa [val,pos] using inc 0
  · have := bOK q s t (inc 2) (inc 3) (inc 4) (fixed 5 (by decide)) (fixed 6 (by decide))
    simp [val,pos]; grind
  · have := cOK q s t (fixed 2 (by decide)) (fixed 3 (by decide)) (fixed 4 (by decide))
      (inc 5) (inc 6)
    simp [val,pos]; grind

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

private theorem covers (q : Bool) (s : Score) (a : Nat) (ha : a < 3) :
    a ∈ (feed q s).map three.author := by
  have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases options _ (member q s) with h | h | h <;>
    apply (h.map three.author).symm.subset <;> simp [U,V,W,three,who] <;> grind

private theorem one (q : Bool) (s : Score) :
    ∀ x ∈ feed q s, ∀ y ∈ feed q s, three.author x = three.author y → x = y := by
  intro x hx y hy eq
  rcases options _ (member q s) with h | h | h <;>
    have m := h.subset hx <;> have n := h.subset hy <;>
    simp [U,V,W,three,who] at m n eq <;> grind

private theorem moving (q : Bool) (s t : Score) (a : Nat) (ha : a < 3)
    (inc : ∀ i, s i ≤ t i) (fixed : ∀ i, three.author i ≠ a → t i = s i) :
    ((feed q t).map three.author).idxOf a ≤ ((feed q s).map three.author).idxOf a ∧
    ∀ x ∈ feed q s, three.author x = a → ∃ y ∈ feed q t, three.author y = a ∧ s x ≤ t y := by
  by_cases hs : Trigger s
  · by_cases ht : Trigger t
    · obtain ⟨le,rank'⟩ := inside q s t a ha inc fixed
      rw [(details q t ht).2 a ha,(details q s hs).2 a ha]
      refine ⟨rank',?_⟩
      intro x hx ax
      obtain ⟨y,hy,ay⟩ := List.mem_map.mp (covers q t a ha)
      refine ⟨y,hy,ay,?_⟩
      rw [(details q t ht).1 y hy,(details q s hs).1 x hx,ax,ay]
      exact le
    · obtain ⟨y,hy,ay,up⟩ := exit_trigger hs ht inc fixed
      have mt : y ∈ feed q t := by simp only [feed,ht,↓reduceIte]; exact hy
      have z : ((feed q t).map three.author).idxOf a = 0 := by
        have ord := sorted q t
        have nd := ((tier_iff _ _).mp (member q t)).1.2
        have r := rank_idxOf_at_front ord nd mt []
        have nil : ((feed q t).filter fun j => decide (ahead t j y)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro j hj higher
          have high := of_decide_eq_true higher
          by_cases aj : three.author j = a
          · rw [one q t j hj y mt (aj.trans ay.symm)] at high
            simp [ahead] at high
          · have le := hs.2 j (((tier_iff _ _).mp (member q t)).1.1.1 hj)
            have eq := fixed j aj
            unfold ahead at high
            grind
        rw [rank,nil,List.append_nil,ay] at r
        simp at r
        exact r
      rw [z]
      refine ⟨Nat.zero_le _,?_⟩
      intro x hx _
      have le := hs.2 x (((tier_iff _ _).mp (member q s)).1.1.1 hx)
      exact ⟨y,mt,ay,by grind⟩
  · have old := covers q s a ha
    rw [feed,ite_eq_right hs] at old
    obtain ⟨_,pos',y,hy,ay,_,up⟩ := improves three s t a inc fixed old
    constructor
    · by_cases ht : Trigger t
      · have aa : a = 0 := by
          apply Classical.byContradiction
          intro ne
          have e0 := fixed 0 (Ne.symm ne)
          have e1 := fixed 1 (Ne.symm ne)
          have tie := ht.1
          exact hs ⟨by grind,fun i hi => Rat.le_trans (inc i) (by rw [← e0]; exact ht.2 i hi)⟩
        rw [(details q t ht).2 a ha,aa]
        simp [pos]
      · simp only [feed,ht,hs,↓reduceIte]
        unfold place at pos'
        omega
    · intro x hx ax
      rw [feed,ite_eq_right hs] at hx
      obtain ⟨z,hz,az,ge⟩ := individual q t y hy
      exact ⟨z,hz,az.trans ay,Rat.le_trans (up x hx ax) ge⟩


theorem safe (q : Bool) : Safe (feed q) := by
  constructor
  · intro s
    have m := ((tier_iff _ _).mp (member q s)).1
    refine ⟨m.1,?_⟩
    intro p v'
    have cap : p.length ≤ 3 := v'.2.1
    have len : (feed q s).length = 3 := by
      rcases options _ (member q s) with h | h | h <;> exact h.length_eq
    refine ⟨by omega,?_⟩
    intro k
    have nd := ((List.take_sublist k (feed q s)).map _).nodup m.2
    rw [distinct,distinct,firsts_id nd,List.length_take,len]
    have := (firsts_sub three.author (p.take k)).length_le
    rw [List.length_take] at this
    omega
  · intro s t a inc stay was
    have ha : a < 3 := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp was
      simp [three,who]; grind
    obtain ⟨x,hx,ax⟩ := List.mem_map.mp was
    obtain ⟨rank',improved⟩ := moving q s t a ha inc stay
    obtain ⟨y,hy,ay,up⟩ := improved x hx ax
    refine ⟨covers q t a ha,Nat.add_le_add_left rank' 1,y,hy,ay,?_,?_⟩
    · intro z hz az
      rw [one q t z hz y hy (az.trans ay.symm)]
      exact Rat.le_refl
    · intro z hz az
      rw [one q s z hz x hx (az.trans ax.symm)]
      exact up

/-- All ties are broken by the baseline ID order. Both rules have
nondecreasing total and individual scores with respect to the baseline. -/
def Upgrade (f : Policy) :=
  Safe f ∧ (∀ s, (f s).Pairwise (ahead s)) ∧
  (∀ s, totalScore s (select three s) ≤ totalScore s (f s)) ∧
  (∀ s, ∀ x ∈ select three s, ∃ y ∈ f s, three.author y = three.author x ∧ s x ≤ s y)

theorem upgrades (q : Bool) : Upgrade (feed q) :=
  ⟨safe q,sorted q,no_loss q,individual q⟩

theorem totals :
    totalScore before (select three before) = 22 ∧
    totalScore after (select three after) = 22 ∧
    totalScore before (feed false before) = 32 ∧ totalScore before (feed true before) = 30 ∧
    totalScore after (feed false after) = 32 ∧ totalScore after (feed true after) = 33 := by
  have b : Trigger before := by decide +kernel
  have a : Trigger after := by decide +kernel
  rw [same_total _ (baseline b),same_total _ (baseline a)]
  simp only [feed,a,b,↓reduceIte]
  decide +kernel

private theorem matching {f : Policy} (h : Safe f) (s : Score) : f s ∈ tier three := by
  have v' := h.1 s
  have coverage := (v'.2 _ ((tier_iff _ _).mp feasible.1).1.1).2 3
  have cap : (f s).length ≤ 3 := v'.1.2.1
  rw [show distinct three U 3 = 3 by decide,distinct,
    List.take_of_length_le cap] at coverage
  have eq := (firsts_sub three.author (f s)).eq_of_length_le (Nat.le_trans cap coverage)
  have unique' := firsts_unique three.author (f s)
  rw [eq] at unique' coverage
  exact (tier_iff _ _).mpr ⟨⟨v'.1,unique'⟩,fun _ m => Nat.le_trans m.1.2.1 coverage⟩

/-- Even allowing the proposed greatest rule to order its output freely
cannot reconcile these two safe, score-sorted improvements. -/
theorem no_greatest :
    ¬ ∃ f : Policy, Safe f ∧ ∀ g : Policy, Upgrade g → ∀ s, NN s →
      totalScore s (g s) ≤ totalScore s (f s) := by
  rintro ⟨f,hf,best⟩
  have win := best _ (upgrades false) before inputs.1
  have win' := best _ (upgrades true) after inputs.2.1
  rw [totals.2.2.1] at win
  rw [totals.2.2.2.2.2] at win'
  refine incompatible (matching hf _) (matching hf _) ?_ win win'
  intro i hi ai
  have was : 1 ∈ (f before).map three.author := List.mem_map.mpr ⟨i,hi,ai⟩
  obtain ⟨_,_,j,hj,aj,_,up⟩ := hf.2 before after 1 inputs.2.2.1 inputs.2.2.2 was
  exact ⟨j,hj,aj,up i hi ai⟩

end ThreadChoice.Three.Sorted

