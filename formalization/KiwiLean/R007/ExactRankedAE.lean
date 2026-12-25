import KiwiLean.R007.ExactCanonicalPairedUpper
import KiwiLean.R007.ExactTwoAreaAE
import KiwiLean.R007.GraphicalLeadingConstants

/-! To get all the partition equivalents it suffices to find a nonzero
a.e. limit of the original conditional two-area masses. This version
discharges the one-partition, integrability and tail hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT PartitionSmooth MacroBridge
open scoped ENNReal NNReal Topology

theorem ranked_of_ae_kernel {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stationary : StationaryPrefactor θ D) {f : ℝ → ℝ → ℝ}
    (test : JointLocalKernelAE θ f) (mass : ¬ ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), f z.1 z.2 = 0) :
    ∃ G C : ℝ, 0 < G ∧ 0 < C ∧
      Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^θ*(comparableProbability n).toReal) atTop (𝓝 C) ∧
      Tendsto (fun n : ℕ => (comparableProbability (2*n)).toReal/((graphicalProbability (2*n)).toReal)^2)
        atTop (𝓝 (C/G^2)) ∧
      Tendsto (fun n : ℕ => (graphicalProbability (2*n)).toReal/(conjugateProbability (2*n)).toReal)
        atTop (𝓝 1) := by
  obtain ⟨k,K,kp,poly⟩ := joint_polynomial_at_stationary tp dp stationary
  obtain ⟨jp,converges⟩ := two_area_numerator_ae test mass kp poly
  obtain ⟨c,cp,_,modal⟩ := stationary_modal_sharp dp stationary
  have bp : 0 < b := Real.log_pos (by norm_num)
  have ep := mul_pos (rpow_pos_of_pos bp (-θ)) cp
  have np := sq_pos_of_pos SideCLT.normalizer_pos
  apply ranked_leading_constants_from_priced_limits θ _ _ ep (div_pos jp np)
    (genuine_pooled_numerator ep modal)
  rw [div_mul_cancel₀ _ np.ne']
  exact converges

#print axioms ranked_of_ae_kernel
end KiwiLean.R007.BlockFourier.Temperature
