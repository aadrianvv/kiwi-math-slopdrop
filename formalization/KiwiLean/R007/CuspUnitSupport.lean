import KiwiLean.R007.CuspSupportColumn
import KiwiLean.R007.GaussianDownwardSupport
import KiwiLean.R007.CoupledReference
import KiwiLean.P4a.WindowGrid
/-! Strictly positive mass below each fixed level on any deterministic positive-length finite white-noise window. No asymptotic or external pins. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem cusp_window_support {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {T : ℝ} (hT : 0<T) (a : ℝ) :
    0 < P.real {w | ∀ q : ℚ, J (interior T (grid T q)) w ≤ a} := by
  obtain ⟨_,U,_,cU,_,hU,_⟩ := coupled_continuous_reference law T
  apply gaussian_downward_support law (fun q : ℚ => interior T (grid T q)) (interior T 0)
    (k:=T*((1/2)*exp (-T))) (by positivity) (fun q => window_interior_column hT.le (grid_mem hT.le q)) _ a
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => hU _ (grid_mem hT.le q))] with w eq
  obtain ⟨z,hz⟩ := isCompact_Icc.bddAbove_image (K:=Icc (0:ℝ) T) (cU w).2.continuousOn
  exact ⟨z,fun q => (eq q).le.trans (hz (mem_image_of_mem _ (grid_mem hT.le q)))⟩

theorem cusp_unit_support {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (a : ℝ) :
    0 < P.real {w | ∀ q : ℚ, J (interior 1 (grid 1 q)) w ≤ a} :=
  cusp_window_support law zero_lt_one a

#print axioms cusp_window_support
#print axioms cusp_unit_support
end KiwiLean.R007.Gaussian
