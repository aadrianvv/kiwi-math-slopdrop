import KiwiLean.R007.UnitPatchObservation
import KiwiLean.R007.UnitGridTransport
import KiwiLean.R007.PinBoxes
/-! The same positive pinned event controls every finite-window patch without a continuity assumption on a realization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law in
theorem pinned_patch_minimum (s r : ℝ) {ι : Type} [Countable ι] (x : ι → ℝ)
    (hx : ∀ i, x i∈Icc 0 1) :
    P.real ({w | ∀ q : ℚ, J (interior 1 (grid 1 q)) w ≤ -1} ∩ whiteBox J 1 (-1) 0) ≤ P.real {w | ∀ i, J (patchLoad s r (x i)) w ≤ -1} := by
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [unit_grid_transport law x hx (-1),
    ae_all_iff.mpr (fun i => patch_observation (J:=J) s r (x i))] with w full peq
  intro hw i
  have L : J beginNoise w ≤ 0 := (hw.2 false).2
  have R : J (endNoise 1) w ≤ 0 := (hw.2 true).2
  have hp (s y : ℝ) : 0 ≤ shrink s * exp y := mul_nonneg (sqrt_nonneg _) (exp_pos _).le
  change J (patchLoad s r (x i)) w ≤ -1
  rw [peq i]
  linarith only [full hw.1 i,mul_nonpos_of_nonneg_of_nonpos (hp s (-(x i)/2)) L,
    mul_nonpos_of_nonneg_of_nonpos (hp r (-(1-x i)/2)) R]


#print axioms pinned_patch_minimum
end KiwiLean.R007.Gaussian
