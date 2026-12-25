import Proof.Ratio

/-!
For a finite pair of pages, choose one rational step so that even a
page's worth of steps stays strictly below every positive cross-page gap.
-/
namespace ThreadChoice.Rigid

private theorem floor_gap (ds : List Rat) :
    ∃ d : Rat, 0 < d ∧ ∀ x ∈ ds, 0 < x → d ≤ x := by
  induction ds with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨d,pos,le⟩ := ih
    by_cases small : 0 < x ∧ x < d
    · refine ⟨x,small.1,?_⟩
      intro y hy py
      rcases List.mem_cons.mp hy with rfl | m
      · exact Rat.le_refl
      · exact Rat.le_trans (Rat.le_of_lt small.2) (le y m py)
    · refine ⟨d,pos,?_⟩
      intro y hy py
      rcases List.mem_cons.mp hy with rfl | m
      · grind
      · exact le y m py

theorem exists_step (xs ys : Page) (s : Score) :
    ∃ g : Rat, 0 < g ∧ ∀ i ∈ xs, ∀ j ∈ ys, s j < s i →
      (xs.length : Rat) * g < s i - s j := by
  let gaps := xs.flatMap (fun i => ys.map (fun j => s i - s j))
  obtain ⟨d,pd,least⟩ := floor_gap gaps
  let n : Rat := xs.length
  have pn : 0 < n + 1 := by have : 0 ≤ n := Rat.natCast_nonneg; grind
  let g := d / (n + 1)
  have pg : 0 < g := (Rat.lt_div_iff pn).mpr (by grind)
  have eq : g * (n + 1) = d := Rat.div_mul_cancel (by grind)
  have lt : n * g < d := by grind
  refine ⟨g,pg,?_⟩
  intro i hi j hj cmp
  have mem : s i - s j ∈ gaps :=
    List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
  have bd := least _ mem (by grind)
  change n * g < _
  grind

theorem exceeds (v : Rat) {g : Rat} (h : 0 < g) :
    ∃ n : Nat, v < (n : Rat) * g := by
  let c := (v / g).ceil
  let n := c.toNat + 1
  have lt : c < (n : Int) := by unfold n; omega
  have gt : (c : Rat) < (n : Rat) := Rat.intCast_lt_intCast.mpr lt
  have le : v / g ≤ (c : Rat) := Rat.le_ceil
  exact ⟨n,(Rat.div_lt_iff h).mp (by grind)⟩

end ThreadChoice.Rigid
