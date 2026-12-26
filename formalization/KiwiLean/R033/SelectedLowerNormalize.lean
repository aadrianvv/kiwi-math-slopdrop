import KiwiLean.R033.SelectedLower

/-! Retaining a test on the second sign leaves a dominated submeasure
on the first lower path. No smoothness assumption is made on the mark. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem selectedLower_normalize {σ : Measure TwoPaths} [IsFiniteMeasure σ]
    {ρ ν : Measure C(ℝ,ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (dom : σ ≤ ρ.prod ρ) {T : Set C(ℝ,ℝ)} (mt : MeasurableSet T)
    {A : Set C(ℝ,ℝ)} (sub : T ⊆ A) (pos : pathSumLaw ρ ν A ≠ 0) :
    ∃ τ : Measure C(ℝ,ℝ), IsFiniteMeasure τ ∧ τ ≤ ρ ∧
      ∀ U : Set C(ℝ,ℝ), MeasurableSet U →
        (pairTotal σ ν).real (U ×ˢ T) =
          (pathSumLaw ρ ν).real A * (pathSumLaw τ ν).real U := by
  let c := pathSumLaw ρ ν A
  have fin : c ≠ ∞ := measure_ne_top _ _
  let M := selectedLower σ ν T
  let τ := c⁻¹ • M
  have le : τ ≤ ρ := by
    intro E
    have h : M E ≤ c * ρ E := ((selectedLower_le dom mt) E).trans
      (mul_le_mul_of_nonneg_right (measure_mono sub) (by positivity))
    change c⁻¹ * M E ≤ ρ E
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c⁻¹)).trans_eq (by rw [← mul_assoc,ENNReal.inv_mul_cancel pos fin,one_mul])
  have ft : IsFiniteMeasure τ := ⟨(le univ).trans_lt (measure_lt_top _ _)⟩
  refine ⟨τ,ft,le,?_⟩
  intro U mu
  have eq : c • τ = M := by
    unfold τ
    rw [smul_smul,ENNReal.mul_inv_cancel pos fin,one_smul]
  rw [measureReal_def,pairTotal_prod mu mt]
  change (pathSumLaw M ν U).toReal = c.toReal * (pathSumLaw τ ν U).toReal
  rw [← eq,pathSumLaw,Measure.prod_smul_left,Measure.map_smul _ addPaths_meas.aemeasurable,
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
  rfl

#print axioms selectedLower_normalize
end KiwiLean.R033
