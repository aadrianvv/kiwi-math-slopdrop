import KiwiLean.R007.UnitPatchObservation
import KiwiLean.R007.PinBoxes
/-! Pairing an already negative window with two nonpositive exterior noises
cannot spoil the threshold at any of the countably many observations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal

theorem patch_preserves_negative {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (s r : ℝ) {ι : Type} [Countable ι] (x : ι → ℝ) :
    ∀ᵐ w ∂P,(∀i,J (interior 1 (x i)) w ≤ -1) → w ∈ whiteBox J 1 (-1) 0 →
      ∀i,J (patchLoad s r (x i)) w ≤ -1 := by
  filter_upwards [ae_all_iff.mpr (fun i => patch_observation (J:=J) s r (x i))] with w peq
  intro hard box i
  have L : J beginNoise w ≤ 0 := (box false).2
  have R : J (endNoise 1) w ≤ 0 := (box true).2
  have hp (s y : ℝ) : 0 ≤ shrink s * exp y := mul_nonneg (sqrt_nonneg _) (exp_pos _).le
  rw [peq i]
  exact ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hp r (-(1-x i)/2)) R)).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hp s (-(x i)/2)) L))).trans (hard i)
#print axioms patch_preserves_negative
end KiwiLean.R007.Gaussian
