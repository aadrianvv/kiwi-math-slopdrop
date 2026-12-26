import KiwiLean.R033.FiniteTestConvergence

/-! Replacing an initial segment by an independent sample preserves the
unconditioned law, for arbitrary dependent data type in each block. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def initialReplace (k : ℕ) (z x : DyadicWorld F) : DyadicWorld F :=
  fun i => if i < k then x i else z i

theorem initialReplace_meas (F : FBM.{0} (1/2)) (k : ℕ) :
    Measurable (Function.uncurry (initialReplace (F:=F) k)) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i < k
  · simp only [Function.uncurry,initialReplace,ite_eq_left h]
    exact (measurable_pi_apply i).comp measurable_snd
  simp only [Function.uncurry,initialReplace,ite_eq_right h]
  exact (measurable_pi_apply i).comp measurable_fst

theorem initialReplace_preserving (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W) (k : ℕ) :
    MeasurePreserving (Function.uncurry (initialReplace k)) (W.prod W) W := by
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure W
  let f := fun y => initialReplace k y z
  let g := fun y => initialReplace k z y
  let r := Function.uncurry (initialReplace (F:=F) k)
  have mr : Measurable r := initialReplace_meas F k
  have mf : Measurable f := mr.comp (measurable_id.prodMk measurable_const)
  have mg : Measurable g := mr.comp (measurable_const.prodMk measurable_id)
  have ip := independent_coordinate_factors ind (A:=Ici k) (B:=Iio k)
    (Set.disjoint_left.mpr fun i h e => (not_lt.mpr (show k ≤ i from h)) e) mf mg
    (fun x y h => by
      funext i
      by_cases hi : i < k
      · simp [f,initialReplace,hi]
      simp only [f,initialReplace,ite_eq_right hi]
      exact h i (le_of_not_gt hi))
    (fun x y h => by
      funext i
      by_cases hi : i < k
      · simp only [g,initialReplace,ite_eq_left hi]
        exact h i hi
      simp [g,initialReplace,hi])
  have pair := ip.map_prod_eq_prod_map_map mf.aemeasurable mg.aemeasurable
  have eq : r ∘ Prod.map f g = r := by
    funext p i
    by_cases h : i < k <;> simp [r,f,g,Function.uncurry,initialReplace,h]
  have same : r ∘ (fun y => (f y,g y)) = id := by
    funext y i
    by_cases h : i < k <;> simp [r,f,g,Function.uncurry,initialReplace,h]
  refine ⟨mr,?_⟩
  change (W.prod W).map r = W
  calc
    _ = ((W.prod W).map (Prod.map f g)).map r := by rw [Measure.map_map mr (mf.prodMap mg),eq]
    _ = _ := by
      rw [←Measure.map_prod_map W W mf mg,←pair,Measure.map_map mr (mf.prodMk mg),same,Measure.map_id]

#print axioms initialReplace_preserving
end KiwiLean.R033
