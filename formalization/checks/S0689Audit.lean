import KiwiLean.S0689.Lower
import KiwiLean.S0689.General
import KiwiLean.S0689.Weighted
import KiwiLean.S0689.Lp
import KiwiLean.S0689.Quotient
import KiwiLean.S0689.Generators
import KiwiLean.S0689.FactorialCyclic
import KiwiLean.S0689.PartialSums
import KiwiLean.S0689.Greedy

#print axioms KiwiLean.S0689.generator_sub_mul_generator_pred
#print axioms KiwiLean.S0689.exists_triple_parameters
#print axioms KiwiLean.S0689.weightedSum_tripleCoeff_eq
#print axioms KiwiLean.S0689.representationCost_tripleCoeff
#print axioms KiwiLean.S0689.gleasonNorm_nonneg
#print axioms KiwiLean.S0689.gleasonNorm_le_one
#print axioms KiwiLean.S0689.generatorRatio_mono
#print axioms KiwiLean.S0689.abs_sum_generator_le_ratio_mul_cost
#print axioms KiwiLean.S0689.one_le_representationCost_of_max
#print axioms KiwiLean.S0689.one_le_representationCost
#print axioms KiwiLean.S0689.gleasonNorm_one
#print axioms KiwiLean.S0689.gleasonNorm_zero
#print axioms KiwiLean.S0689.factorialDiameter_eq_one
#print axioms KiwiLean.S0689.General.abs_sum_le_mul_cost
#print axioms KiwiLean.S0689.General.lowerBound_le_cost_of_max
#print axioms KiwiLean.S0689.General.lowerBound_le_representationCost
#print axioms KiwiLean.S0689.General.lowerBound_le_norm_one
#print axioms KiwiLean.S0689.General.zero_lt_norm_one
#print axioms KiwiLean.S0689.General.one_div_M_le_representationCost_of_weightedSum_zero
#print axioms KiwiLean.S0689.General.weightedSum_sub
#print axioms KiwiLean.S0689.General.one_div_M_le_representationCost_sub_of_relations
#print axioms KiwiLean.S0689.General.weightedSum_add
#print axioms KiwiLean.S0689.General.weightedSum_neg
#print axioms KiwiLean.S0689.General.representationCost_neg
#print axioms KiwiLean.S0689.General.representationCost_add_le
#print axioms KiwiLean.S0689.General.norm_zero
#print axioms KiwiLean.S0689.General.norm_neg
#print axioms KiwiLean.S0689.General.norm_add_le
#print axioms KiwiLean.S0689.Weighted.weightTerm_add_le
#print axioms KiwiLean.S0689.Weighted.summableWeighted_add
#print axioms KiwiLean.S0689.Weighted.summableWeighted_sub
#print axioms KiwiLean.S0689.Weighted.weightedNorm_nonneg
#print axioms KiwiLean.S0689.Weighted.weightedNorm_add_le
#print axioms KiwiLean.S0689.Weighted.weightedNorm_sub_le
#print axioms KiwiLean.S0689.Weighted.weightedNorm_eq_zero_iff
#print axioms KiwiLean.S0689.Weighted.ofFinsupp_injective
#print axioms KiwiLean.S0689.Weighted.weightedNorm_ofFinsupp
#print axioms KiwiLean.S0689.Weighted.dist_ofFinsupp
#print axioms KiwiLean.S0689.Weighted.one_div_M_le_dist_ofFinsupp_of_relations
#print axioms KiwiLean.S0689.Weighted.exists_positive_uniform_distance_ofFinsupp_relations
#print axioms KiwiLean.S0689.Weighted.summableWeighted_nsmul
#print axioms KiwiLean.S0689.Weighted.summableWeighted_zsmul
#print axioms KiwiLean.S0689.Weighted.tailNorm_eq_tsum_compl_range
#print axioms KiwiLean.S0689.Weighted.tendsto_tailNorm
#print axioms KiwiLean.S0689.Weighted.dist_headSeq
#print axioms KiwiLean.S0689.Weighted.tendsto_headSeq
#print axioms KiwiLean.S0689.Weighted.tendsto_ofFinsupp_headFinsupp
#print axioms KiwiLean.S0689.Weighted.exists_ofFinsupp_dist_lt
#print axioms KiwiLean.S0689.Weighted.memLp_toLpFun
#print axioms KiwiLean.S0689.Weighted.norm_toLp
#print axioms KiwiLean.S0689.Weighted.dist_toLp
#print axioms KiwiLean.S0689.Weighted.isometry_toLp
#print axioms KiwiLean.S0689.Weighted.isClosed_scaled_intRange
#print axioms KiwiLean.S0689.Weighted.range_toLp_eq
#print axioms KiwiLean.S0689.Weighted.isClosed_range_toLp
#print axioms KiwiLean.S0689.Weighted.toLpRangeEquiv
#print axioms KiwiLean.S0689.Weighted.instCompleteSpaceSeq
#print axioms KiwiLean.S0689.Weighted.norm_seq
#print axioms KiwiLean.S0689.Weighted.one_div_M_le_dist_of_mem_relations
#print axioms KiwiLean.S0689.Weighted.isClosed_relations
#print axioms KiwiLean.S0689.Weighted.completeSpace_relations_quotient
#print axioms KiwiLean.S0689.Weighted.norm_quotient_ofFinsupp
#print axioms KiwiLean.S0689.Weighted.norm_integerClass
#print axioms KiwiLean.S0689.Weighted.integerClass_add
#print axioms KiwiLean.S0689.Weighted.dist_integerClass
#print axioms KiwiLean.S0689.Weighted.quotient_ofFinsupp_eq_integerClass
#print axioms KiwiLean.S0689.Weighted.dist_quotient_ofFinsupp
#print axioms KiwiLean.S0689.Weighted.exists_integerClass_dist_lt
#print axioms KiwiLean.S0689.Weighted.denseRange_integerClass
#print axioms KiwiLean.S0689.Weighted.integerClass_zsmul
#print axioms KiwiLean.S0689.Weighted.norm_integerClass_generator_le
#print axioms KiwiLean.S0689.Weighted.tendsto_integerClass_generator
#print axioms KiwiLean.S0689.Weighted.integerClass_weightedSum_mem
#print axioms KiwiLean.S0689.Weighted.eq_top_of_isOpen_of_eventually_generator_mem
#print axioms KiwiLean.S0689.Weighted.eq_top_of_isOpen_of_tendsto_generator
#print axioms KiwiLean.S0689.Weighted.topologicalClosure_zmultiples_integerClass_eq_top
#print axioms KiwiLean.S0689.Weighted.topologicalClosure_zmultiples_integerClass_eq_top_of_tendsto
#print axioms KiwiLean.S0689.Weighted.dense_cyclic_integerClasses_of_admissible
#print axioms KiwiLean.S0689.generator_bezout
#print axioms KiwiLean.S0689.isCoprime_generator_succ
#print axioms KiwiLean.S0689.weightedSum_pairCoeff
#print axioms KiwiLean.S0689.exists_tail_weightedSum_eq_one
#print axioms KiwiLean.S0689.tendsto_weight
#print axioms KiwiLean.S0689.factorial_dense_cyclic_integerClasses
#print axioms KiwiLean.S0689.Weighted.sum_Ico_weightTerm_le_tailNorm
#print axioms KiwiLean.S0689.Weighted.tailNorm_nonneg
#print axioms KiwiLean.S0689.Weighted.abs_sum_Ico_div_le_tailNorm
#print axioms KiwiLean.S0689.Weighted.one_add_le_of_strictMono_int
#print axioms KiwiLean.S0689.Weighted.tendsto_cast_of_strictMono_int
#print axioms KiwiLean.S0689.Weighted.tendsto_partialSum_div
#print axioms KiwiLean.S0689.Weighted.cast_intPartialSum
#print axioms KiwiLean.S0689.Weighted.eventually_isGreedyCutoff
#print axioms KiwiLean.S0689.Weighted.exists_isGreedyCutoff
#print axioms KiwiLean.S0689.Weighted.abs_sub_greedyRound_le
#print axioms KiwiLean.S0689.Weighted.abs_sub_greedyRound_mul_le
