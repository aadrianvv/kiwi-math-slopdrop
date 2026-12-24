import KiwiLean.R007.ReferenceRatePositive
/-! Simultaneous one-output and two-independent-output reference equivalents,
in the original nonnegative orientation. The exponents are θ and 2θ and the
leading constants C and C², not two unrelated exponential rates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem positive_grid_reference {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ C : ℝ, 0<θ ∧ 0<C ∧ Tendsto (fun t=>exp (θ*t)*P.real {w|∀q:ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C) := by
  obtain ⟨Ω',m,P',hP',J',L'⟩ := exists_family KiwiLean.P4a.Driving
  obtain ⟨θ,C,_,ht,hc,_,H,_,_⟩ := matched_positive_prefactors law L'
  exact ⟨θ,C,ht,hc,H⟩
end KiwiLean.R007.Gaussian
