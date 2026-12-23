import KiwiLean.R404.ReservoirProductInversion

/-! Transport §7 to the actual law of a selected reservoir at any
center, in the centered representation used by §9 inversion. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404
theorem norm_centeredPhaseMean_eq_latticePhase (μ : Measure ℕ) (θ v : ℝ) :
    ‖centeredPhaseMean μ θ v‖ = ‖∫ k, latticePhase θ k ∂μ‖ := by
  rw [centeredPhaseMean_eq,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]


#print axioms norm_centeredPhaseMean_eq_latticePhase
end KiwiLean.R404
