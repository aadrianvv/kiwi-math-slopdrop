import KiwiLean.S0512.FiniteLaw
import KiwiLean.S0512.General
import KiwiLean.S0512.DualPointwise
import KiwiLean.S0512.DualExpectation
import KiwiLean.S0512.Regimes
import KiwiLean.S0512.Mixing
import KiwiLean.S0512.Law
import KiwiLean.S0512.Reflect
import KiwiLean.S0512.Construction
import KiwiLean.S0512.Threshold
import KiwiLean.S0512.Endpoints
import KiwiLean.S0512.Unconstrained

#print axioms KiwiLean.S0512.one_sub_dualC_mul_denom
#print axioms KiwiLean.S0512.capped_dual_identity
#print axioms KiwiLean.S0512.pairPrior_dual_eq
#print axioms KiwiLean.S0512.pairPrior_nonneg
#print axioms KiwiLean.S0512.pairPrior_div_high_le_one
#print axioms KiwiLean.S0512.atomMass_nonneg
#print axioms KiwiLean.S0512.atomMass_total
#print axioms KiwiLean.S0512.atomMass_prior
#print axioms KiwiLean.S0512.calibrated_forecastX
#print axioms KiwiLean.S0512.calibrated_forecastY
#print axioms KiwiLean.S0512.disagreementMass_eq
#print axioms KiwiLean.S0512.finite_law_dual_eq
#print axioms KiwiLean.S0512.finite_law_spec
#print axioms KiwiLean.S0512.General.pointCalibrated_of_product
#print axioms KiwiLean.S0512.General.correction_eq_zero
#print axioms KiwiLean.S0512.General.expectation_mono
#print axioms KiwiLean.S0512.General.expectation_dual_expand
#print axioms KiwiLean.S0512.General.expectation_dual_bound
#print axioms KiwiLean.S0512.forecastR_high
#print axioms KiwiLean.S0512.lowQ_nonneg
#print axioms KiwiLean.S0512.neg_dualA_div_two_le_forecastR
#print axioms KiwiLean.S0512.forecastQ_le_half
#print axioms KiwiLean.S0512.lowQ_mono
#print axioms KiwiLean.S0512.dual_false_of_disagreement
#print axioms KiwiLean.S0512.dual_false_of_no_disagreement
#print axioms KiwiLean.S0512.dual_true_of_no_disagreement
#print axioms KiwiLean.S0512.General.forecast_ne_zero_of_calibrated
#print axioms KiwiLean.S0512.General.expectation_dual_bound_of_support
#print axioms KiwiLean.S0512.dual_true_of_disagreement
#print axioms KiwiLean.S0512.dual_pointwise
#print axioms KiwiLean.S0512.dual_pointwise_of_domain
#print axioms KiwiLean.S0512.calibrated_dual_expectation_bound
#print axioms KiwiLean.S0512.dual_bound_iff_feasible
#print axioms KiwiLean.S0512.pairRoot_pairPrior
#print axioms KiwiLean.S0512.nonlinearG_pairPrior
#print axioms KiwiLean.S0512.pairPrior_pairRoot
#print axioms KiwiLean.S0512.pairRoot_mem
#print axioms KiwiLean.S0512.finite_law_nonlinear
#print axioms KiwiLean.S0512.feasiblePoly_iff_le_threshold
#print axioms KiwiLean.S0512.feasiblePairRoot_of_le_thresholdP
#print axioms KiwiLean.S0512.calibrated_nonlinear_upper_of_feasible
#print axioms KiwiLean.S0512.mixMass_nonneg
#print axioms KiwiLean.S0512.expectation_mixMass
#print axioms KiwiLean.S0512.mixMass_total_eq_one
#print axioms KiwiLean.S0512.prior_mixMass
#print axioms KiwiLean.S0512.disagreement_mixMass
#print axioms KiwiLean.S0512.fiberMass_mixMass
#print axioms KiwiLean.S0512.fiberOutcome_mixMass
#print axioms KiwiLean.S0512.pointCalibrated_mixMass
#print axioms KiwiLean.S0512.lawMass_nonneg
#print axioms KiwiLean.S0512.lawMass_total
#print axioms KiwiLean.S0512.lawPrior
#print axioms KiwiLean.S0512.lawCalibratedX
#print axioms KiwiLean.S0512.lawCalibratedY
#print axioms KiwiLean.S0512.lawDisagreement
#print axioms KiwiLean.S0512.outcome_reflectB
#print axioms KiwiLean.S0512.prior_reflectB
#print axioms KiwiLean.S0512.prior_reflectB_eq_one_sub
#print axioms KiwiLean.S0512.disagreement_reflectForecast
#print axioms KiwiLean.S0512.fiberMass_reflectForecast
#print axioms KiwiLean.S0512.fiberOutcome_reflectB
#print axioms KiwiLean.S0512.pointCalibrated_reflectB
#print axioms KiwiLean.S0512.reflectForecast_nonneg
#print axioms KiwiLean.S0512.reflectForecast_le_one
#print axioms KiwiLean.S0512.nonlinearFiniteLaw
#print axioms KiwiLean.S0512.FiniteAttainingLaw.reflect
#print axioms KiwiLean.S0512.FiniteAttainingLaw.mix
#print axioms KiwiLean.S0512.mixWeight_mem
#print axioms KiwiLean.S0512.mixWeight_prior
#print axioms KiwiLean.S0512.flatS_nonneg
#print axioms KiwiLean.S0512.flatP_eq_one_sub_flatS
#print axioms KiwiLean.S0512.high_forecastE
#print axioms KiwiLean.S0512.nonlinearG_flatS
#print axioms KiwiLean.S0512.flatBaseFiniteLaw
#print axioms KiwiLean.S0512.flatFiniteLaw
#print axioms KiwiLean.S0512.flatP_pos
#print axioms KiwiLean.S0512.flatP_lt_half
#print axioms KiwiLean.S0512.thresholdP_pos
#print axioms KiwiLean.S0512.thresholdP_lt_flatP
#print axioms KiwiLean.S0512.threshold_ordering
#print axioms KiwiLean.S0512.feasiblePoly_thresholdL
#print axioms KiwiLean.S0512.dualA_eq_of_feasiblePoly_eq
#print axioms KiwiLean.S0512.dualA_thresholdL
#print axioms KiwiLean.S0512.threshold_dual_line
#print axioms KiwiLean.S0512.flatP_dual_line_of_dualA_eq
#print axioms KiwiLean.S0512.flatP_threshold_dual_line
#print axioms KiwiLean.S0512.thresholdBaseFiniteLaw
#print axioms KiwiLean.S0512.dual_line_eq_affineG
#print axioms KiwiLean.S0512.mixWeight_eq_affine
#print axioms KiwiLean.S0512.one_sub_mixWeight_eq_affine
#print axioms KiwiLean.S0512.affineFiniteLaw
#print axioms KiwiLean.S0512.calibrated_affine_upper
#print axioms KiwiLean.S0512.forecast_ne_one_of_calibrated
#print axioms KiwiLean.S0512.bool_eq_false_of_forecast_zero
#print axioms KiwiLean.S0512.bool_eq_true_of_forecast_one
#print axioms KiwiLean.S0512.not_disagreement_one_of_support
#print axioms KiwiLean.S0512.disagreement_one_eq_zero
#print axioms KiwiLean.S0512.bernoulliMass_nonneg
#print axioms KiwiLean.S0512.bernoulliMass_total
#print axioms KiwiLean.S0512.bernoulliPrior
#print axioms KiwiLean.S0512.pointCalibrated_constant
#print axioms KiwiLean.S0512.constantFiniteLaw
#print axioms KiwiLean.S0512.halfQ
#print axioms KiwiLean.S0512.halfR
#print axioms KiwiLean.S0512.neg_one_le_halfR
#print axioms KiwiLean.S0512.half_dual_false
#print axioms KiwiLean.S0512.half_dual_true
#print axioms KiwiLean.S0512.calibrated_half_upper
#print axioms KiwiLean.S0512.calibrated_half_upper_min
#print axioms KiwiLean.S0512.pointCalibrated_outcome
#print axioms KiwiLean.S0512.halfBaseFiniteLaw
#print axioms KiwiLean.S0512.halfFiniteLaw
#print axioms KiwiLean.S0512.oneFiniteLaw
#print axioms KiwiLean.S0512.unconstrainedQ_low
#print axioms KiwiLean.S0512.unconstrainedQ_high
#print axioms KiwiLean.S0512.unconstrainedR_low
#print axioms KiwiLean.S0512.unconstrainedR_high
#print axioms KiwiLean.S0512.unconstrainedQ_le
#print axioms KiwiLean.S0512.neg_forecastE_div_le_unconstrainedR
#print axioms KiwiLean.S0512.flatS_add_gap_div
#print axioms KiwiLean.S0512.unconstrained_dual_false
#print axioms KiwiLean.S0512.unconstrained_dual_true
#print axioms KiwiLean.S0512.calibrated_unconstrained_upper
