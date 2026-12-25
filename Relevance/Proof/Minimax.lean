import Proof.Cycle

/-!
Sharp worst-case obstruction on a cycle with k authors and k threads.
The only feasible full-diversity assignments are indexed by Bool (Cycle.lean).
The rule may depend upon all scores, all identities and the graph. The graph
and identities are fixed for the duration of a path. No neutrality is assumed.
-/
namespace ThreadChoice.Cycle

abbrev Scores := Bool → Nat → Nat

/-- All authors occur once. The position key only specifies their order. -/
structure Rule where
  pick : Scores → Bool
  pos : Scores → Nat → Nat

def prior (k : Nat) (r : Rule) (s : Scores) (i : Nat) :=
  (List.range k).filter (fun j => decide (r.pos s j < r.pos s i))

def rank (k : Nat) (r : Rule) (s : Scores) (i : Nat) :=
  (prior k r s i).length + 1

def Raises (k : Nat) (s t : Scores) (a : Nat) : Prop :=
  (∀ b i, i < k → s b i ≤ t b i) ∧ (∀ b i, i < k → i ≠ a → t b i = s b i)

def Protects (k : Nat) (r : Rule) : Prop :=
  ∀ s t a, a < k → Raises k s t a →
    s (r.pick s) a ≤ t (r.pick t) a ∧ rank k r t a ≤ rank k r s a

/-- The order restriction applies only on the cycle. No tie policy needed. -/
def Sorted (k : Nat) (r : Rule) : Prop :=
  ∀ s i j, i < k → j < k → s (r.pick s) i < s (r.pick s) j → r.pos s j < r.pos s i

def total (k : Nat) (s : Scores) (b : Bool) :=
  ((List.range k).map (s b)).sum

/-- Assign coordinate zero to the side's high author, and k-1 to the other.
Internal authors have the same coordinates on both sides. -/
def idx (k : Nat) (b : Bool) (i : Nat) : Nat :=
  if b then (if i = 0 then k-1 else if i = k-1 then 0 else i) else i

def start (k H : Nat) : Scores := fun b i =>
  if idx k b i = 0 then H else k-1-idx k b i

/-- t is the number of raised tweets. The index is in the coordinates
of the initially chosen side b. Both paths start at the very same input. -/
def step (k H : Nat) (b : Bool) (t : Nat) : Scores := fun c i =>
  if c ≠ b ∧ idx k b i < t then H-1-idx k b i else start k H c i

variable {k H : Nat} {b : Bool}

private theorem bounds (hk : 2 ≤ k) (b : Bool) {i : Nat} (hi : i < k) :
    idx k b i < k ∧ idx k b (idx k b i) = i := by
  cases b <;> simp [idx] <;> grind

private theorem inj (hk : 2 ≤ k) {i j : Nat} (hi : i < k) (hj : j < k)
    (e : idx k b i = idx k b j) : i = j := by
  rw [← (bounds hk b hi).2, e, (bounds hk b hj).2]

private theorem flip (hk : 2 ≤ k) {i : Nat} (_hi : i < k) :
    idx k (!b) i = 0 ↔ idx k b i = k-1 := by
  cases b <;> simp [idx] <;> grind

@[simp] theorem initial (k H : Nat) (b : Bool) : step k H b 0 = start k H := by
  funext c i
  simp [step]

@[simp] theorem stay (k H t : Nat) (b : Bool) (i : Nat) :
    step k H b t b i = start k H b i := by simp [step]

private theorem raised (hk : 2 ≤ k) (hH : 2*k < H) (b : Bool) {t : Nat}
    (ht : t < k-1) :
    Raises k (step k H b t) (step k H b (t+1)) (idx k b t) := by
  constructor
  · intro c i hi
    by_cases same : c = b
    · simp [same]
    have other : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    have := flip (b := b) hk hi
    simp [step, start]
    grind
  · intro c i hi ne
    have diff : idx k b i ≠ t := fun e => ne (by rw [← e,(bounds hk b hi).2])
    unfold step
    grind

private theorem mem_prior {r : Rule} {s : Scores} {i j : Nat} :
    j ∈ prior k r s i ↔ j < k ∧ r.pos s j < r.pos s i := by simp [prior]

/-- Every author ahead of the improver would still be ahead. The other
side's original leader, previously last, would also be ahead. -/
private theorem rank_loss (hk : 2 ≤ k) (hH : 2*k < H) {r : Rule} (ord : Sorted k r)
    {t : Nat} (ht : t < k-1)
    (old : r.pick (step k H b t) = b) (new : r.pick (step k H b (t+1)) = !b) :
    rank k r (step k H b t) (idx k b t) < rank k r (step k H b (t+1)) (idx k b t) := by
  let a := idx k b t
  let z := idx k b (k-1)
  let s := step k H b t
  let u := step k H b (t+1)
  obtain ⟨ha,ea⟩ := bounds hk b (show t < k by omega)
  obtain ⟨hz,ez⟩ := bounds hk b (show k-1 < k by omega)
  have ahead : ∀ j ∈ prior k r s a, idx k b j < t := by
    intro j hj
    obtain ⟨hj,lt⟩ := mem_prior.mp hj
    apply Classical.byContradiction
    intro ng
    have ne : idx k b j ≠ t := by
      intro e
      have eq := inj (b := b) hk hj ha (e.trans ea.symm)
      exact (Nat.ne_of_lt lt) (congrArg (r.pos s) eq)
    have gt := ord s j a hj ha (by
      simp only [s,old,stay,a,start,ea]
      grind)
    exact (Nat.not_lt_of_ge (Nat.le_of_lt gt)) lt
  have fresh : z ∉ prior k r s a := by
    intro h
    have h' := ahead z h
    dsimp [z] at h'
    omega
  have subset : z :: prior k r s a ⊆ prior k r u a := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · apply mem_prior.mpr
      refine ⟨hz,ord u a z ha hz ?_⟩
      have f := (flip (b := b) hk hz).mpr ez
      simp [u,new,step,a,z,ea,ez,start,f]
      <;> grind
    · have hlt := ahead j h
      have hj := (mem_prior.mp h).1
      apply mem_prior.mpr
      refine ⟨hj,ord u a j ha hj ?_⟩
      simp [u,new,step,a,ea,show idx k b j < t + 1 by omega]
      <;> omega
  have nd : (z :: prior k r s a).Nodup :=
    List.nodup_cons.mpr ⟨fresh, List.filter_sublist.nodup List.nodup_range⟩
  have len := nd.length_le_of_subset subset
  rw [List.length_cons] at len
  exact Nat.add_lt_add_right len 1

/-- At each step switching is forbidden. When k = 2 there is just the
first step, where a switch decreases the author's displayed score. -/
theorem forced (hk : 2 ≤ k) (hH : 2*k < H) {r : Rule} (prot : Protects k r)
    (ord : k = 2 ∨ Sorted k r) (first : r.pick (start k H) = b)
    {t : Nat} (ht : t ≤ k-1) : r.pick (step k H b t) = b := by
  induction t with
  | zero => simpa
  | succ t ih =>
    have prev := ih (by omega)
    apply Classical.byContradiction
    intro ne
    have next : r.pick (step k H b (t+1)) = !b := by
      cases b <;> simp_all
    obtain ⟨ha,ea⟩ := bounds hk b (show t < k by omega)
    obtain ⟨score,pos⟩ := prot _ _ _ ha (raised hk hH b (by omega : t < k-1))
    by_cases zero : t = 0
    · rw [prev,next] at score
      subst t
      simp [step,start,ea] at score
      omega
    have so : Sorted k r := ord.resolve_left (by omega)
    exact Nat.not_lt_of_ge pos (rank_loss hk hH so (by omega) prev next)


/-- The selected total is at most one high tweet plus a small tail. -/
private theorem small (hk : 2 ≤ k) (H : Nat) (b : Bool) (xs : List Nat)
    (nd : xs.Nodup) (inK : ∀ i ∈ xs, i < k) :
    (xs.map (start k H b)).sum ≤ H + xs.length * k := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨nm,un⟩ := List.nodup_cons.mp nd
    have hi := inK i List.mem_cons_self
    have tail : ∀ j ∈ xs, j < k := fun j h => inK j (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    by_cases zero : idx k b i = 0
    · have tiny : ∀ ys : List Nat, ys ⊆ xs → (ys.map (start k H b)).sum ≤ ys.length * k := by
        intro ys sub
        induction ys with
        | nil => simp
        | cons j ys ih' =>
          obtain ⟨mem,sb⟩ := List.cons_subset.mp sub
          have ne : idx k b j ≠ 0 := by
            intro eq
            exact nm ((inj (b := b) hk (tail j mem) hi (eq.trans zero.symm)) ▸ mem)
          have lt := ih' sb
          rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
          simp only [start,ne,↓reduceIte] at *
          omega
      have := tiny xs (by exact fun _ h => h)
      rw [show start k H b i = H by simp [start,zero]]
      omega
    · have := ih un tail
      rw [show start k H b i = k-1-idx k b i by simp [start,zero]]
      omega

private theorem large (hk : 2 ≤ k) (H : Nat) (b : Bool) (xs : List Nat)
    (inK : ∀ i ∈ xs, i < k) :
    xs.length * (H-k) ≤ (xs.map (step k H b (k-1) (!b))).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := inK i List.mem_cons_self
    have tail := ih fun j h => inK j (List.mem_cons_of_mem _ h)
    have bd := (bounds hk b hi).1
    have flip0 := flip (b := b) hk hi
    have high : H-k ≤ step k H b (k-1) (!b) i := by
      simp [step,start]
      grind
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Bad inputs work for any rule, even one that anticipates the construction.
p/q denotes the proposed fraction of the optimal total, strictly above 1/k.
Scores are unbounded naturals. The policy is deterministic and may use IDs. -/
theorem sharp {r : Rule} (hk : 2 ≤ k) (prot : Protects k r)
    (ord : k = 2 ∨ Sorted k r) {p q : Nat} (_hq : 0 < q) (better : q < p*k) :
    ∃ s : Scores, q * total k s (r.pick s) < p * total k s (!(r.pick s)) := by
  let H := p*k*k + q*(k*k) + 2*k + 1
  have huge : 2*k < H := by unfold H; omega
  let b := r.pick (start k H)
  let u := step k H b (k-1)
  have pick : r.pick u = b := forced hk huge prot ord rfl (Nat.le_refl _)
  have rng : ∀ i ∈ List.range k, i < k := fun _ h => List.mem_range.mp h
  have lo : total k u b ≤ H + k*k := by
    have sm := small hk H b (List.range k) List.nodup_range rng
    rw [List.length_range] at sm
    have eq : u b = start k H b := funext (stay k H _ b)
    rw [total,eq]
    exact sm
  have hi : k * (H-k) ≤ total k u (!b) := by
    have lg := large hk H b (List.range k) rng
    rw [List.length_range] at lg
    exact lg
  refine ⟨u,?_⟩
  rw [pick]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q lo)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left p hi)
  have sep := Nat.mul_le_mul_right H (show q+1 ≤ p*k by omega)
  rw [Nat.add_mul,Nat.one_mul] at sep
  rw [Nat.mul_add,← Nat.mul_assoc p k,Nat.mul_sub]
  have budget : p*k*k + q*(k*k) < H := by unfold H; omega
  omega

end ThreadChoice.Cycle
