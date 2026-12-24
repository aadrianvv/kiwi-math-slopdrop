import KiwiLean.R007.FinitePinTransfer
import KiwiLean.R007.PinRectangles
/-! Remove the independent padding from the stationary Gaussian moving
average. The resulting limit is for the literal white-noise integral over
[0,T], not the full-line field restricted to this interval or a logarithmic
decay rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem finite_reference_prefactor {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ C : ℝ, 0 ≤ θ ∧ 0 < C ∧ Tendsto (fun t => exp (θ*t) *
      P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}) atTop (𝓝 C) := by
  obtain ⟨Ω',m,P',hP',J',L'⟩ := exists_family KiwiLean.P4a.Driving
  obtain ⟨θ,hθ,R⟩ := white_rectangle_prefactor law L'
  obtain ⟨C,hC,lim⟩ := finite_reference_prefactor_at law R
  exact ⟨θ,C,hθ,hC,lim⟩

theorem finite_reference_continuous_prefactor {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ (θ C : ℝ) (U : ℝ → ℝ → Ω → ℝ), 0 ≤ θ ∧ 0 < C ∧
      (∀ T t, Measurable (U T t)) ∧ (∀ T w, Continuous (fun t => U T t w)) ∧
      (∀ T t, t ∈ Icc 0 T → ⇑(J (interior T t)) =ᵐ[P] U T t) ∧
      Tendsto (fun t => exp (θ*t)*P.real {w | ∀ x ∈ Icc 0 t, U t x w ≤ 0}) atTop (𝓝 C) := by
  choose B U hm hc he ht hsplit using coupled_continuous_reference law
  obtain ⟨θ,C,hθ,hC,H⟩ := finite_reference_prefactor law
  refine ⟨θ,C,U,hθ,hC,fun T t => (hm T t).2,fun T w => (hc T w).2,ht,H.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
  apply congrArg (fun z : ℝ => exp (θ*t)*z)
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => ht t (grid t q) (grid_mem h q))] with w eq
  apply propext
  exact (forall_congr' (fun q => by rw [eq q])).trans (grid_test h (Y:=fun x => U t x w) ((hc t w).2))

#print axioms finite_reference_prefactor
#print axioms finite_reference_continuous_prefactor
end KiwiLean.R007.Gaussian
