import KiwiLean.R033.WindowPairLaw

/-! Sliding a cut between the marked lower portion and the free upper
portion leaves the law of the sum unchanged. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def pathSumLaw (σ τ : Measure C(ℝ,ℝ)) := (σ.prod τ).map addPaths

instance (σ τ : Measure C(ℝ,ℝ)) [IsFiniteMeasure σ] [IsFiniteMeasure τ] :
    IsFiniteMeasure (pathSumLaw σ τ) := by unfold pathSumLaw; infer_instance

theorem pathSumLaw_assoc (σ τ ρ : Measure C(ℝ,ℝ)) [IsFiniteMeasure σ]
    [IsFiniteMeasure τ] [IsFiniteMeasure ρ] :
    pathSumLaw (pathSumLaw σ τ) ρ = pathSumLaw σ (pathSumLaw τ ρ) := by
  let X := C(ℝ,ℝ)
  let a := Prod.map addPaths (@id X)
  let b := Prod.map (@id X) addPaths
  have p : MeasurePreserving addPaths (σ.prod τ) (pathSumLaw σ τ) := ⟨addPaths_meas,rfl⟩
  have q : MeasurePreserving addPaths (τ.prod ρ) (pathSumLaw τ ρ) := ⟨addPaths_meas,rfl⟩
  have l := p.prod (MeasurePreserving.id ρ)
  have r := ((MeasurePreserving.id σ).prod q).comp (measurePreserving_prodAssoc σ τ ρ)
  have eq : addPaths ∘ a = addPaths ∘ b ∘ MeasurableEquiv.prodAssoc := by
    funext z
    exact add_assoc z.1.1 z.1.2 z.2
  unfold pathSumLaw at *
  rw [← l.map_eq,← r.map_eq,Measure.map_map addPaths_meas l.measurable,
    Measure.map_map addPaths_meas r.measurable]
  exact congrArg (Measure.map · ((σ.prod τ).prod ρ)) eq

theorem pathSumLaw_window {a b c : ℝ} (L : PathLaw (windowKernel a c))
    (R : PathLaw (windowKernel c b)) (Q : PathLaw (windowKernel a b)) :
    pathSumLaw L.rowMeasure R.rowMeasure = Q.rowMeasure := by
  have p : MeasurePreserving L.path L.μ L.rowMeasure := ⟨L.path_meas,rfl⟩
  have q : MeasurePreserving R.path R.μ R.rowMeasure := ⟨R.path_meas,rfl⟩
  unfold pathSumLaw
  rw [← (p.prod q).map_eq,Measure.map_map addPaths_meas (p.prod q).measurable]
  exact (independentWindow L R).path_law_unique Q

theorem pathSumLaw_slide {a b c d : ℝ} (L : PathLaw (windowKernel a b))
    (R : PathLaw (windowKernel b d)) (U : PathLaw (windowKernel a c))
    (V : PathLaw (windowKernel c d)) (M : PathLaw (windowKernel b c))
    {τ : Measure C(ℝ,ℝ)} [IsFiniteMeasure τ] (dom : τ ≤ L.rowMeasure) :
    ∃ γ : Measure C(ℝ,ℝ), IsFiniteMeasure γ ∧ γ ≤ U.rowMeasure ∧
      pathSumLaw τ R.rowMeasure = pathSumLaw γ V.rowMeasure := by
  refine ⟨pathSumLaw τ M.rowMeasure,inferInstance,?_,?_⟩
  · rw [← pathSumLaw_window L M U]
    exact Measure.map_mono (Measure.prod_mono dom le_rfl) addPaths_meas
  · rw [pathSumLaw_assoc,pathSumLaw_window M V R]

#print axioms pathSumLaw_slide
end KiwiLean.R033
