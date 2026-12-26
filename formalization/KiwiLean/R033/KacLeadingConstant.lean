import KiwiLean.R033.IIDLawEquivalent
import KiwiLean.R033.SechExactRate

/-! R033. For an iid real coefficient law of variance one, a logarithmic
second moment gives a positive leading constant for real-root avoidance
along even degrees. The exponent is 3/4 at mean zero and 3/8 otherwise.
The constant depends only on the common law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped Topology ProbabilityTheory

theorem kac_iid_leading_constant
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (unit : Var[id;ν] = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (fun x : ℝ => x^2 * log (2+|x|)^γ) ν) :
    let α : ℝ := if (∫ x, x ∂ν) = 0 then 3/4 else 3/8
    ∃ b : ℝ, 0 < b ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ), iIndepFun X μ → (∀ i, Measurable (X i)) →
      (∀ i, HasLaw (X i) ν μ) → Tendsto (fun k : ℕ => ((2*k : ℕ) : ℝ)^α *
        μ.real {ω | ∀ x : ℝ, ∑ i ∈ Finset.range (2*k+1), X i ω * x^i ≠ 0}) atTop (𝓝 b) := by
  obtain ⟨G⟩ := path_exists continuous_stationary_reference
  simpa only [Avoid,kac,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] using
    kac_iid_law_equivalent_of_sech G (sech_exact_prefactor G) ν unit hg mom

#print axioms kac_iid_leading_constant
end KiwiLean.R033
