import KiwiLean.S0282.Geometry
import KiwiLean.S0282.Embedding
import KiwiLean.S0282.Syndrome
import KiwiLean.S0282.Progressions
import KiwiLean.S0282.Selection
import KiwiLean.S0282.Random
import KiwiLean.S0282.ShortVectors
import KiwiLean.S0282.Pairs
import KiwiLean.S0282.Sphere
import KiwiLean.S0282.Sign
import KiwiLean.S0282.SignTransfer
import KiwiLean.S0282.Shell
import KiwiLean.S0282.Sums
import KiwiLean.S0282.Mass
import KiwiLean.S0282.Construction
import KiwiLean.S0282.Cardinality
import KiwiLean.S0282.IntegerMass
import KiwiLean.S0282.Parameters
import KiwiLean.S0282.Explicit
import KiwiLean.S0282.Sequence
import KiwiLean.S0282.Growth
import KiwiLean.S0282.Closure

#print axioms KiwiLean.S0282.constant_of_sphere_threeAP
#print axioms KiwiLean.S0282.two_norm_step_sq_le_four_width
#print axioms KiwiLean.S0282.digit_cast
#print axioms KiwiLean.S0282.digit_lt_base
#print axioms KiwiLean.S0282.ofDigits_digit_eq
#print axioms KiwiLean.S0282.embed_eq_ofDigits_sub
#print axioms KiwiLean.S0282.embed_injective
#print axioms KiwiLean.S0282.embed_add
#print axioms KiwiLean.S0282.embed_two_smul
#print axioms KiwiLean.S0282.threeAP_of_embed_eq
#print axioms KiwiLean.S0282.embed_eq_of_threeAP
#print axioms KiwiLean.S0282.intCast_ne_zero_of_abs_lt
#print axioms KiwiLean.S0282.syndromeInt_add
#print axioms KiwiLean.S0282.syndromeInt_sub
#print axioms KiwiLean.S0282.coordWeight_intCast_le
#print axioms KiwiLean.S0282.coordWeight_le_sum_sq
#print axioms KiwiLean.S0282.coordWeight_le_norm_sq
#print axioms KiwiLean.S0282.eq_zero_of_shell_threeAP_of_noShortKernel
#print axioms KiwiLean.S0282.inBox_add_of_sumBox
#print axioms KiwiLean.S0282.inBox_two_smul_of_sumBox
#print axioms KiwiLean.S0282.constant_of_embedded_shell_threeAP
#print axioms KiwiLean.S0282.exists_large_cell_of_weighted_bad_bound
#print axioms KiwiLean.S0282.sum_cell_card
#print axioms KiwiLean.S0282.div_card_le_sum_cell_card_sq
#print axioms KiwiLean.S0282.exists_large_syndrome_cell
#print axioms KiwiLean.S0282.syndromeHom_surjective
#print axioms KiwiLean.S0282.card_syndrome_ker_mul
#print axioms KiwiLean.S0282.card_filter_syndrome_eq_zero_mul
#print axioms KiwiLean.S0282.exists_syndrome_ne_zero_of_card_lt
#print axioms KiwiLean.S0282.card_syndromeFailures_mul_le
#print axioms KiwiLean.S0282.four_card_syndromeFailures_lt
#print axioms KiwiLean.S0282.length_supportEntries
#print axioms KiwiLean.S0282.mem_supportEntries_iff
#print axioms KiwiLean.S0282.supportEntries_injective
#print axioms KiwiLean.S0282.mem_codeLists_of_length_le
#print axioms KiwiLean.S0282.card_codeLists_le
#print axioms KiwiLean.S0282.card_shortVectors_le_codeLists
#print axioms KiwiLean.S0282.card_shortVectors_le
#print axioms KiwiLean.S0282.card_shortVectors_zmod_le
#print axioms KiwiLean.S0282.exists_noShortKernel_of_card_shortVectors_lt
#print axioms KiwiLean.S0282.exists_noShortKernel_of_bound_lt
#print axioms KiwiLean.S0282.exists_noShortKernel
#print axioms KiwiLean.S0282.sum_common_syndrome_ite
#print axioms KiwiLean.S0282.sum_sameCellBadTotal
#print axioms KiwiLean.S0282.card_pairFiber_mul_of_ne
#print axioms KiwiLean.S0282.card_pairFiber_self
#print axioms KiwiLean.S0282.four_card_filter_gt_lt
#print axioms KiwiLean.S0282.exists_not_mem_and_le_four_mul
#print axioms KiwiLean.S0282.sum_sameCellBadIntTotal
#print axioms KiwiLean.S0282.card_diagonalPairs_le
#print axioms KiwiLean.S0282.sum_sameCellBadIntTotal_le
#print axioms KiwiLean.S0282.exists_kernel_and_sameCellBad_le
#print axioms KiwiLean.S0282.exists_large_syndrome_cell_of_random
#print axioms KiwiLean.S0282.boxVec_injective
#print axioms KiwiLean.S0282.abs_boxVec_le
#print axioms KiwiLean.S0282.boxVec_mem_box
#print axioms KiwiLean.S0282.card_box
#print axioms KiwiLean.S0282.energy_le_of_mem_box
#print axioms KiwiLean.S0282.card_box_eq_sum_sphere
#print axioms KiwiLean.S0282.exists_large_sphere
#print axioms KiwiLean.S0282.exists_large_sphere_real
#print axioms KiwiLean.S0282.abs_le_of_mem_box
#print axioms KiwiLean.S0282.abs_sub_lt_of_mem_sphere
#print axioms KiwiLean.S0282.sumBox_of_mem_sphere
#print axioms KiwiLean.S0282.norm_sq_vec_eq_energy
#print axioms KiwiLean.S0282.vec_injective
#print axioms KiwiLean.S0282.constant_of_integer_sphere_threeAP
#print axioms KiwiLean.S0282.mem_box_of_abs_le
#print axioms KiwiLean.S0282.mem_box_iff_abs_le
#print axioms KiwiLean.S0282.flip_apply_same
#print axioms KiwiLean.S0282.flip_apply_of_ne
#print axioms KiwiLean.S0282.flip_involutive
#print axioms KiwiLean.S0282.flip_ne_self
#print axioms KiwiLean.S0282.sign_flip_same
#print axioms KiwiLean.S0282.sign_sq
#print axioms KiwiLean.S0282.sum_sign_pair_eq_zero_of_ne
#print axioms KiwiLean.S0282.applySign_involutive
#print axioms KiwiLean.S0282.energy_applySign
#print axioms KiwiLean.S0282.applySign_mem_box
#print axioms KiwiLean.S0282.applySign_mem_sphere
#print axioms KiwiLean.S0282.inner_applySign
#print axioms KiwiLean.S0282.inner_sq_applySign
#print axioms KiwiLean.S0282.sum_signTerm
#print axioms KiwiLean.S0282.sum_inner_sq_applySign
#print axioms KiwiLean.S0282.card_signPairs
#print axioms KiwiLean.S0282.card_signBad_mul_w_sq_le
#print axioms KiwiLean.S0282.sum_mul_sq_le_of_mem_box
#print axioms KiwiLean.S0282.card_signBad_mul_w_sq_le_box
#print axioms KiwiLean.S0282.card_sourceBad
#print axioms KiwiLean.S0282.card_sourceBad_eq_sphereBad_mul_signPairs
#print axioms KiwiLean.S0282.card_sourceBad_mul_w_sq_le
#print axioms KiwiLean.S0282.card_sphereBad_le
#print axioms KiwiLean.S0282.energy_add_cast
#print axioms KiwiLean.S0282.shellBadPairs_eq_sphereBad
#print axioms KiwiLean.S0282.exists_large_shell_cell_of_random
#print axioms KiwiLean.S0282.badPair_iff_shellBadValue
#print axioms KiwiLean.S0282.sumBox_of_mem_sumSet
#print axioms KiwiLean.S0282.shell_of_mem_shellSums
#print axioms KiwiLean.S0282.sumBox_of_mem_shellSums
#print axioms KiwiLean.S0282.syndrome_of_mem_shellSums
#print axioms KiwiLean.S0282.constant_of_shellSums_threeAP
#print axioms KiwiLean.S0282.constant_of_embeddedShellSums_threeAP
#print axioms KiwiLean.S0282.card_cellBadPairs_add_goodPairs
#print axioms KiwiLean.S0282.mem_shellSums_sum_iff
#print axioms KiwiLean.S0282.weightedGoodMass_eq_goodPairs
#print axioms KiwiLean.S0282.sameCellBad_shellBadPairs
#print axioms KiwiLean.S0282.weightedGoodMass_lower_of_bad_le
#print axioms KiwiLean.S0282.inBox_of_mem_sphere
#print axioms KiwiLean.S0282.inBox_add_of_mem_sphere
#print axioms KiwiLean.S0282.inBox_two_smul_of_mem_sphere
#print axioms KiwiLean.S0282.constant_of_embeddedCell_threeAP
#print axioms KiwiLean.S0282.exists_finiteShellConstruction
#print axioms KiwiLean.S0282.embeddedCell_card_of_inBox
#print axioms KiwiLean.S0282.embeddedCell_card_sphere
#print axioms KiwiLean.S0282.sumSet_subset_box
#print axioms KiwiLean.S0282.embeddedCell_add_eq_embeddedSumSet
#print axioms KiwiLean.S0282.card_embeddedCell_add_le
#print axioms KiwiLean.S0282.card_embeddedCell_add_sphere_le
#print axioms KiwiLean.S0282.embeddedShellSums_subset_embeddedCell_add
#print axioms KiwiLean.S0282.integerWeightedMass_eq_card_filter
#print axioms KiwiLean.S0282.embeddedCell_card_lower_bound
#print axioms KiwiLean.S0282.embeddedCell_pos_of_lower_bound
#print axioms KiwiLean.S0282.finiteShellConstruction_cardinality
#print axioms KiwiLean.S0282.inBox_of_mem_shellSums
#print axioms KiwiLean.S0282.embedded_sum_mem_embeddedShellSums_iff
#print axioms KiwiLean.S0282.integerWeightedMass_embeddedShellSums_eq
#print axioms KiwiLean.S0282.integerWeightedMass_le_card_sq
#print axioms KiwiLean.S0282.integerWeightedMass_div_card_sq_le_one
#print axioms KiwiLean.S0282.integerWeightedMass_finiteShellConstruction
#print axioms KiwiLean.S0282.finiteShellConstruction_mass_bounds
#print axioms KiwiLean.S0282.mul_pow_le_mul_pow_of_one_le
#print axioms KiwiLean.S0282.explicit_kernel_inequality
#print axioms KiwiLean.S0282.explicit_kernel_inequality_32
#print axioms KiwiLean.S0282.exists_explicitShellConstruction
#print axioms KiwiLean.S0282.explicit_box_lower
#print axioms KiwiLean.S0282.explicitA_card
#print axioms KiwiLean.S0282.explicit_sumset_card_le
#print axioms KiwiLean.S0282.explicit_n_lower
#print axioms KiwiLean.S0282.explicit_sumset_card_le_mul
#print axioms KiwiLean.S0282.explicit_sphere_pos
#print axioms KiwiLean.S0282.explicitA_threeAP
#print axioms KiwiLean.S0282.explicitS_threeAP
#print axioms KiwiLean.S0282.explicitS_subset_sumset
#print axioms KiwiLean.S0282.explicit_Q_div_sphereN_le
#print axioms KiwiLean.S0282.explicit_mass_bounds
#print axioms KiwiLean.S0282.explicit_eta
#print axioms KiwiLean.S0282.explicitBadCoefficient_le
#print axioms KiwiLean.S0282.explicit_mass_lower_simple
#print axioms KiwiLean.S0282.explicitN_le_box
#print axioms KiwiLean.S0282.explicitN_le_D_sq_pow
#print axioms KiwiLean.S0282.seqN_lower
#print axioms KiwiLean.S0282.seqN_pos
#print axioms KiwiLean.S0282.seqMass_lower
#print axioms KiwiLean.S0282.seqMass_upper
#print axioms KiwiLean.S0282.seqSumset_card_le
#print axioms KiwiLean.S0282.seqA_threeAP
#print axioms KiwiLean.S0282.seqS_threeAP
#print axioms KiwiLean.S0282.seqS_subset_sumset
#print axioms KiwiLean.S0282.seqN_tendsto_atTop
#print axioms KiwiLean.S0282.seqD_tendsto_atTop
#print axioms KiwiLean.S0282.seqMass_tendsto_one
#print axioms KiwiLean.S0282.seqN_lower_dim
#print axioms KiwiLean.S0282.seqN_upper_dim
#print axioms KiwiLean.S0282.seq_logN_lower
#print axioms KiwiLean.S0282.seq_logN_upper
#print axioms KiwiLean.S0282.seq_logD_pos
#print axioms KiwiLean.S0282.seq_logD_one_lt
#print axioms KiwiLean.S0282.seq_logN_pos
#print axioms KiwiLean.S0282.seq_logN_one_lt
#print axioms KiwiLean.S0282.seq_logLogN_pos
#print axioms KiwiLean.S0282.seq_logLogN_upper
#print axioms KiwiLean.S0282.seq_power_le_exp
#print axioms KiwiLean.S0282.seq_sumset_exp_bound
#print axioms KiwiLean.S0282.s0282_ranked_closure
#print axioms KiwiLean.S0282.seqMass_eventually_gt
#print axioms KiwiLean.S0282.seqLogN_tendsto_atTop
#print axioms KiwiLean.S0282.seqLogLogN_tendsto_atTop
#print axioms KiwiLean.S0282.seq_sumset_rpow_eventually
#print axioms KiwiLean.S0282.seq_counterexample_eventually
