import KiwiLean.R033.IIDCenteredLower

/-! Reflection preserves the hypotheses of the centered theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem reflected_centered (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν) :
    let ρ := ν.map (fun x => -x)
    (∫ x, x ∂ρ) = 0 ∧ (∫ x, x^2 ∂ρ) = 1 ∧ Integrable (momentLoad (fun x : ℝ => x) γ) ρ := by
  intro ρ
  have neg : Measurable (fun x : ℝ => -x) := measurable_id.neg
  have mm : Measurable (momentLoad (fun x : ℝ => x) γ) := by
    unfold momentLoad
    fun_prop
  unfold ρ
  refine ⟨?_,?_,?_⟩
  · rw [integral_map neg.aemeasurable (by fun_prop)]
    rw [integral_neg,m0,neg_zero]
  · rw [integral_map neg.aemeasurable (by fun_prop)]
    simpa only [neg_sq] using m2
  · rw [integrable_map_measure mm.aestronglyMeasurable neg.aemeasurable]
    have e : momentLoad (fun x : ℝ => x) γ ∘ (fun x => -x) = momentLoad (fun x : ℝ => x) γ := by
      funext x
      simp [momentLoad]
    rw [e]
    exact mom

theorem centered_memLp_two {ν : Measure ℝ} (m2 : (∫ x, x^2 ∂ν) = 1) :
    MemLp (fun x : ℝ => x) 2 ν := by
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  by_contra fail
  have e : (∫ x, x^2 ∂ν) = 0 := integral_undef fail
  exact zero_ne_one (e.symm.trans m2)

#print axioms reflected_centered
end KiwiLean.R033
