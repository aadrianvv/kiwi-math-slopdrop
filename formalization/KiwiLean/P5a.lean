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

/-! The relation between mean and sample-path exponents holds for any iid
real walk. The sharp mean orders remain to be proved. The other imports
cover individual steps in the clock and forest arguments. -/
namespace KiwiLean.P5a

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
