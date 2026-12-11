import KiwiLean.PermutationCompression.Wave42_6Main
import KiwiLean.PermutationCompression.Wave42_6Counterexample
import KiwiLean.PermutationCompression.Wave42_6Limit
import KiwiLean.PermutationCompression.Wave42_6Deterministic
import KiwiLean.PermutationCompression.Wave42_6MatrixWorst

/-! Wave 42.6: the full sharp worst-case random-permutation compression bound.
The proof uses finite averages with exact one- and two-image laws and matches
Mathlib's matrix L2 operator norm. -/

#print axioms KiwiLean.Wave42_6.worstMean_order
#print axioms KiwiLean.Wave42_6.no_uniform_sqrt_ratio_bound
#print axioms KiwiLean.Wave42_6.worstMean_tendsto_one
#print axioms KiwiLean.Wave42_6.compression_norm_of_high_rank
#print axioms KiwiLean.Wave42_6.compressionMatrix_eq_matrix_product
#print axioms KiwiLean.Wave42_6.compressionMatrix_norm
#print axioms KiwiLean.Wave42_6.matrixWorst_order
