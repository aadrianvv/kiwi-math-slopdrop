import KiwiLean.R189.GaussianUnitInitialization
import KiwiLean.R189.MatchedUniformEndpoints

/-!
# The coarse Gram–Schmidt window for a normalized factor

The actual two Gaussian starting masses are derived from unit lower
bounds for the primal and dual minima. Each factor can use the same
global rank parameter. No stable-factor or sharp-width claim here.
-/

namespace KiwiLean.R189.CoarseNormalizedFactor

open Module MeasureTheory MatchedProjection GaussianUnitInitialization
open MatchedRankInduction MatchedUniformEndpoints
noncomputable section

theorem exists_common_window_of_unit_floors {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (n : ℕ) (positiveRank : 0 < finrank ℝ E) (dimLe : finrank ℝ E ≤ n)
    (detOne : ZLattice.covolume L volume = 1)
    (unitPrimal : ∀ x : L, x ≠ 0 → 1 ≤ ‖x.1‖)
    (unitDual : ∀ x : integralDual L, x ≠ 0 → 1 ≤ ‖x.1‖) :
    HasBoundedGSBasis L (uniformLo n) (uniformHi n) := by
  have nPositive : 0 < n := positiveRank.trans_le dimLe
  apply exists_uniform_gs_basis_at_common_rank L n nPositive dimLe
  have hp : (0:ℝ) < (finrank ℝ E:ℝ) := by exact_mod_cast positiveRank
  have hr : (finrank ℝ E:ℝ) ≤ (n:ℝ) := by exact_mod_cast dimLe
  have scale : 1 / ((n:ℝ)+1)^2 ≤ 1/(finrank ℝ E:ℝ) := by
    apply one_div_le_one_div_of_le hp
    nlinarith [sq_nonneg (n:ℝ)]
  exact ⟨by positivity, scale, by rw [detOne]; norm_num, by rw [detOne]; norm_num,
    theta_initial_le_two L n dimLe unitPrimal,
    theta_initial_le_two (integralDual L) n dimLe unitDual⟩

end

end KiwiLean.R189.CoarseNormalizedFactor
