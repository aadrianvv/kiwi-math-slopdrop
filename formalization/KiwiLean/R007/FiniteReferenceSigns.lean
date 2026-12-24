import KiwiLean.R007.PositiveGridReference
import KiwiLean.R007.NonnegativeGridTransfer
/-! Simultaneous one-output and two-independent-output reference equivalents,
in the original nonnegative orientation. The exponents are θ and 2θ and the
leading constants C and C², not two unrelated exponential rates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem nonnegative_reference_prefactors {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ (θ C : ℝ) (U : ℝ → ℝ → Ω → ℝ), 0 < θ ∧ 0 < C ∧
      (∀ T t, Measurable (U T t)) ∧ (∀ T w, Continuous (fun t => U T t w)) ∧
      (∀ T t, t ∈ Icc 0 T → ⇑(J (interior T t)) =ᵐ[P] U T t) ∧
      let A := fun T => {w | ∀ t ∈ Icc 0 T, 0 ≤ U T t w}
      Tendsto (fun t => exp (θ*t)*P.real (A t)) atTop (𝓝 C) ∧
      Tendsto (fun t => exp (2*θ*t)*(P.prod P).real (A t ×ˢ A t)) atTop (𝓝 (C^2)) :=
  nonnegative_of_positive_grid law (positive_grid_reference law)
end KiwiLean.R007.Gaussian
