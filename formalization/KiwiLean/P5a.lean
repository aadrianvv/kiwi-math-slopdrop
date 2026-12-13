import KiwiLean.P5a.MovingGrouped
import KiwiLean.P5a.FinePower
import KiwiLean.P5a.ClockSeparationLoss
import KiwiLean.P5a.DenseComparison
import KiwiLean.P5a.SparseSelection
import KiwiLean.P5a.SparseScanCode
import KiwiLean.P5a.SparseLeavesTime
import KiwiLean.P5a.ScanBudget
import KiwiLean.P5a.FineUnion
import KiwiLean.P5a.FineMean
import KiwiLean.P5a.PathBounds
import KiwiLean.P5a.ClockCorrectionFine
import KiwiLean.P5a.DenseScanReplay
import KiwiLean.P5a.DenseScanOccupation
import KiwiLean.P5a.PolicyCodeBudget
import KiwiLean.P5a.MovingPiecesVariance
import KiwiLean.P5a.MovingMartingale
import KiwiLean.P5a.BernsteinCode
import KiwiLean.P5a.SimpleLower
import KiwiLean.P5a.GraftTruncate
import KiwiLean.P5a.Grid
import KiwiLean.P5a.TentAllocation
import KiwiLean.P5a.OccupationGlobal
import KiwiLean.P5a.Concatenate
import KiwiLean.P5a.Transfer
import KiwiLean.P5a.Symmetry
import KiwiLean.P5a.BernsteinClock
import KiwiLean.P5a.UpperDyadic
import KiwiLean.P5a.IterationDyadic
import KiwiLean.P5a.DriftSharp
import KiwiLean.P5a.DriftForest
import KiwiLean.P5a.OffspringBand

import KiwiLean.P5a.ABPQuestion
import KiwiLean.P5a.LatticeSelector
import KiwiLean.P5a.SpreadOrder

/-! Sharp logarithmic orders for centered walks, with separate lattice
and spread-out hypotheses exactly where the lower bounds need them. -/
namespace KiwiLean.P5a

#print axioms CenteredWalk.sharp_upper
#print axioms CenteredWalk.abp_upper
#print axioms SimpleWalk.abp_lower
#print axioms CenteredWalk.lattice_sharp
#print axioms Renewal.spread_out_rates
#print axioms Renewal.density_rates
#print axioms Replay.selector

#print axioms Unread.fresh
#print axioms QueryPlan.reward_law
#print axioms QueryPlan.retained_gain
#print axioms Query.band.unique
#print axioms Query.band.grid_reservation
#print axioms Query.allocated_support
#print axioms Query.Schedule.recorded
#print axioms Query.Schedule.disjoint
#print axioms Query.cells_card_lower
#print axioms Query.Window.nested_gain
#print axioms Query.Window.successful_gain
#print axioms Query.Window.chosen_error
#print axioms Query.Window.failure
#print axioms Query.profile_grid_energy
#print axioms Query.allocatedDensity_energy
#print axioms Forest.Realized.score_le
#print axioms Forest.score_allocate
#print axioms stopped_endpoint_tail
#print axioms stopped_tent_failure
#print axioms exists_lis_clock_bound
#print axioms ordered_blockClock_le_occupation
#print axioms maxOccupation_localized
#print axioms Query.Window.keep_congr
#print axioms Query.Window.sum_child
#print axioms Query.unread_noise
#print axioms Query.Regime.excess
#print axioms Query.Regime.mean
#print axioms Query.Regime.child_variance
#print axioms Query.Window.allocation_integral
#print axioms Query.Window.expected_child_scores_le_stack
#print axioms Query.SplitComparison.localBounds
#print axioms Forest.treeLaw_generation
#print axioms Forest.forestLaw_graft
#print axioms Forest.stack_law
#print axioms Forest.scored_forest
#print axioms Forest.split_comparison
#print axioms Forest.sharp_lower
#print axioms Forest.forest_cutoff
#print axioms Forest.signedContour_same_path
#print axioms Forest.signed_sum_mean
#print axioms SimpleWalk.forest_comparison
#print axioms SimpleWalk.sharp_lower
#print axioms IID.maxPosition_tail
#print axioms IID.dyadic_localization
#print axioms ClockLaw.uniform_interval
#print axioms ClockGrid.IntervalComparison.preliminary
#print axioms CenteredWalk.log_cube_upper
#print axioms SimpleWalk.probability_lower
#print axioms SimpleWalk.ae_lower
#print axioms CenteredWalk.probability_upper
#print axioms CenteredWalk.ae_upper
#print axioms ClockGrid.occupation_of_fine
#print axioms CenteredWalk.upper_of_fine
#print axioms ClockGrid.canonical_correction_error
#print axioms ClockGrid.canonicalFineControl
#print axioms DenseScan.Valid.code_length
#print axioms DenseScan.Valid.target_records
#print axioms PolicyCode.sparse_length
#print axioms PolicyCode.dense_length
#print axioms ClockLaw.moving_weight
#print axioms MovingPieces.variance_sum_dyadic
#print axioms MovingVariance.moving_variance
#print axioms bernstein_code_event
#print axioms ClockLaw.dense_comparison
#print axioms ClockLaw.moving_policy_code
#print axioms DenseScan.Valid.realized_variance
#print axioms ClockGrid.SplitErrors.adjacent_separation
#print axioms ClockGrid.CutControl.adjacent_loss
#print axioms SparseGrid.describe_length
#print axioms SparseGrid.recovered_density
#print axioms SparseGrid.selected_label
#print axioms SparseScan.code_length_of_errors
#print axioms ScanBudget.eventually_sum_le
#print axioms FineBins.exists_envelope_of_density_scale
#print axioms FineBins.Envelope.conditional
#print axioms FineBins.exists_lis_word
#print axioms FineBins.lis_union_clock
#print axioms ClockLaw.maxOccupation_le_root
#print axioms ClockLaw.fine_mean_bound
#print axioms ClockLaw.fine_power
#print axioms CenteredWalk.density_of_occupation
#print axioms CenteredWalk.density_upper
#print axioms CenteredWalk.density_of_fine
#print axioms ClockLaw.moving_comparison
#print axioms ClockLaw.moving_grid_variance
#print axioms IID.reach_add
#print axioms IID.lower_tail
#print axioms IID.upper_tail
#print axioms IID.reverse_markov
#print axioms IID.tight
#print axioms IID.sqrt_le_mean
#print axioms IID.mean_upper_tail
#print axioms IID.mean_lower_tail
#print axioms IID.ae_mean_comparison
#print axioms IID.ae_log_power
#print axioms IID.ae_of_sharp_mean
#print axioms sum_clock_le
#print axioms exists_clock_scale
#print axioms integral_weighted_clockNoise_sub_sq_le
#print axioms simultaneous_bernstein_polynomial
#print axioms clockComparison_tail
#print axioms mean_clock_imbalance
#print axioms upper_of_tree
#print axioms tree_comparison_sum
#print axioms refinement_sum
#print axioms generation_log_mgf_le
#print axioms offspring_band_gain
#print axioms offspring_weighted_mgf
#print axioms forest_split_drift
#print axioms query_split_drift
#print axioms Iteration.LocalBounds.lower
#print axioms Iteration.LocalBounds.tail

end KiwiLean.P5a
