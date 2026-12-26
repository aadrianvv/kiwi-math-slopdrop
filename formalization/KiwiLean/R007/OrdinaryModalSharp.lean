import KiwiLean.R007.OrdinaryModalCoefficient
import KiwiLean.R007.OrdinaryGibbsEquivalent
import KiwiLean.R007.ExactFirstTwoModal

/-! Full exact-area transfer at the modal side. The ordinary Gibbs
coefficient is computed in the side normalization. Conversion to the
inverse-temperature normalization precedes the two-adjacent-area
identity and the removal of pooling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT Gaussian
open scoped ENNReal NNReal Topology

theorem stationary_modal_sharp {θ D : ℝ} (dp : 0 < D) (stationary : StationaryPrefactor θ D) :
    ∃ c : ℝ, 0 < c ∧ OrdinaryFamilyLimit (ordinaryNormalized θ) b c ∧
      OrdinaryModalSharp θ (b^(-θ)*c) := by
  have bp : 0 < b := Real.log_pos (by norm_num)
  have bu : b < 1 := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).mpr (by
    linarith only [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)])
  obtain ⟨c,cp,H⟩ := ordinary_gibbs_equivalent dp stationary bp bu.le
  exact ⟨c,cp,H,ordinary_modal_coefficient H⟩

theorem stationary_single_partition_constants {θ D : ℝ} (dp : 0 < D)
    (stationary : StationaryPrefactor θ D) :
    ∃ c : ℝ, 0 < c ∧ OrdinaryFamilyLimit (ordinaryNormalized θ) b c ∧
      let G := continuumArea b^(θ/2)*(b^(-θ)*c)
      0 < G ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 G) := by
  obtain ⟨c,cp,H,M⟩ := stationary_modal_sharp dp stationary
  have bp : 0 < b := Real.log_pos (by norm_num)
  have pos := mul_pos (Real.rpow_pos_of_pos bp (-θ)) cp
  exact ⟨c,cp,H,mul_pos (Real.rpow_pos_of_pos continuum_area_at_center_pos _) pos,
    first_two_from_ordinary_modal pos M⟩

#print axioms stationary_modal_sharp
#print axioms stationary_single_partition_constants
end KiwiLean.R007.BlockFourier.Temperature
