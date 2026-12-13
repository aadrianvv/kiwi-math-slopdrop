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
