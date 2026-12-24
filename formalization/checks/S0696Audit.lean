import KiwiLean.S0696.Modular
import KiwiLean.S0696.Cycle
import KiwiLean.S0696.Inverse
import KiwiLean.S0696.Delete
import KiwiLean.S0696.Surface
import KiwiLean.S0696.Links
import KiwiLean.S0696.DLinks
import KiwiLean.S0696.BLinks
import KiwiLean.S0696.Counts
import KiwiLean.S0696.Connected
import KiwiLean.S0696.EdgeCounts
import KiwiLean.S0696.TriangleCounts
import KiwiLean.S0696.Orientability
import KiwiLean.S0696.Genus
import KiwiLean.S0696.Flag
import KiwiLean.S0696.Density
import KiwiLean.S0696.StellarS0696

#print axioms KiwiLean.S0696.permVec_normSq
#print axioms KiwiLean.S0696.normSq_add_add_normSq_sub
#print axioms KiwiLean.S0696.dot_add_sub
#print axioms KiwiLean.S0696.sum_ite_two
#print axioms KiwiLean.S0696.normalSwap_normSq_sub
#print axioms KiwiLean.S0696.coord_sq_le_normSq
#print axioms KiwiLean.S0696.coord_bounds_of_normSq_eq_two
#print axioms KiwiLean.S0696.unique_sum_of_normalSwap
#print axioms KiwiLean.S0696.sum_ite_three
#print axioms KiwiLean.S0696.normSq_eq_three_add_remainder
#print axioms KiwiLean.S0696.permVec_injective
#print axioms KiwiLean.S0696.skipCycle_normSq_sub
#print axioms KiwiLean.S0696.coord_bounds_of_normSq_eq_six
#print axioms KiwiLean.S0696.unique_sum_of_skipCycle
#print axioms KiwiLean.S0696.modVec_eq_iff_of_abs_lt
#print axioms KiwiLean.S0696.permVecMod_add_eq_iff
#print axioms KiwiLean.S0696.permVec_perm_injective
#print axioms KiwiLean.S0696.unique_sum_mod_of_normalSwap
#print axioms KiwiLean.S0696.unique_sum_mod_of_skipCycle
#print axioms KiwiLean.S0696.coordSum_permVecMod
#print axioms KiwiLean.S0696.coordSum_add
#print axioms KiwiLean.S0696.tripartiteGraph
#print axioms KiwiLean.S0696.ne_of_normalSwap
#print axioms KiwiLean.S0696.ne_of_skipCycle
#print axioms KiwiLean.S0696.exists_normal_pair_skipCycle
#print axioms KiwiLean.S0696.adjSwap_insertIdx_succ
#print axioms KiwiLean.S0696.adjChain_permutationsAux
#print axioms KiwiLean.S0696.gray_perm_permutations'
#print axioms KiwiLean.S0696.mem_gray_iff
#print axioms KiwiLean.S0696.nodup_gray
#print axioms KiwiLean.S0696.length_gray
#print axioms KiwiLean.S0696.adjChain_gray
#print axioms KiwiLean.S0696.cyclicAdjSwap_gray
#print axioms KiwiLean.S0696.listVector_apply
#print axioms KiwiLean.S0696.normalSwap_listVector
#print axioms KiwiLean.S0696.listVector_injective
#print axioms KiwiLean.S0696.adjChain_grayVectors
#print axioms KiwiLean.S0696.nodup_grayVectors
#print axioms KiwiLean.S0696.length_grayVectors
#print axioms KiwiLean.S0696.cyclicNormalSwap_grayVectors
#print axioms KiwiLean.S0696.doubleAdjSwap_skipCycle
#print axioms KiwiLean.S0696.take_three_gray_cons
#print axioms KiwiLean.S0696.deletedGrayVectors_spec
#print axioms KiwiLean.S0696.adjChain_deletedGrayVectors
#print axioms KiwiLean.S0696.nodup_deletedGrayVectors
#print axioms KiwiLean.S0696.length_deletedGrayVectors
#print axioms KiwiLean.S0696.cyclicGrayMove_deletedGrayVectors
#print axioms KiwiLean.S0696.cycleSum_unique
#print axioms KiwiLean.S0696.cycleSum_injective
#print axioms KiwiLean.S0696.card_deletedCycleSumSet
#print axioms KiwiLean.S0696.odd_length_deletedGrayVectors
#print axioms KiwiLean.S0696.modCycleSum_unique
#print axioms KiwiLean.S0696.modCycleSum_injective
#print axioms KiwiLean.S0696.card_deletedModGraySet
#print axioms KiwiLean.S0696.card_deletedModCycleSumSet
#print axioms KiwiLean.S0696.s0696Graph
#print axioms KiwiLean.S0696.coordSum_cycleVec
#print axioms KiwiLean.S0696.coordSum_cycleSum
#print axioms KiwiLean.S0696.orderedTriangle_ab_adj
#print axioms KiwiLean.S0696.orderedTriangle_ad_adj
#print axioms KiwiLean.S0696.orderedTriangle_adjacencies_iff
#print axioms KiwiLean.S0696.mem_deletedModCycleSumSet_iff
#print axioms KiwiLean.S0696.orderedTriangle_adjacencies_iff_index
#print axioms KiwiLean.S0696.exists_orderedTriangle_of_adj
#print axioms KiwiLean.S0696.ALinkGraph
#print axioms KiwiLean.S0696.nodup_aLinkList
#print axioms KiwiLean.S0696.isChain_aLinkClosedList
#print axioms KiwiLean.S0696.aLinkWalk_isCycle
#print axioms KiwiLean.S0696.length_aLinkWalk
#print axioms KiwiLean.S0696.aLinkWalk_isHamiltonianCycle
#print axioms KiwiLean.S0696.aLinkGraph_connected
#print axioms KiwiLean.S0696.aLinkBVertex_adj_aLinkDVertex_iff
#print axioms KiwiLean.S0696.aLinkMap_injective
#print axioms KiwiLean.S0696.aLinkMap_surjective
#print axioms KiwiLean.S0696.aLinkIso
#print axioms KiwiLean.S0696.actualALinkWalk_isHamiltonianCycle
#print axioms KiwiLean.S0696.actualALinkWalk_length
#print axioms KiwiLean.S0696.induced_aNeighborGraph_connected
#print axioms KiwiLean.S0696.coordSum_sub
#print axioms KiwiLean.S0696.dRoot_adj_dLinkBVertex
#print axioms KiwiLean.S0696.dRoot_adj_dLinkAVertex
#print axioms KiwiLean.S0696.dLinkBVertex_adj_dLinkAVertex_iff
#print axioms KiwiLean.S0696.dLinkMap_injective
#print axioms KiwiLean.S0696.dLinkMap_surjective
#print axioms KiwiLean.S0696.dLinkIso
#print axioms KiwiLean.S0696.actualDLinkWalk_isHamiltonianCycle
#print axioms KiwiLean.S0696.actualDLinkWalk_length
#print axioms KiwiLean.S0696.induced_dNeighborGraph_connected
#print axioms KiwiLean.S0696.BLinkGraph
#print axioms KiwiLean.S0696.nodup_bLinkList
#print axioms KiwiLean.S0696.isChain_bLinkClosedList
#print axioms KiwiLean.S0696.bLinkWalk_isCycle
#print axioms KiwiLean.S0696.length_bLinkWalk
#print axioms KiwiLean.S0696.bLinkWalk_isHamiltonianCycle
#print axioms KiwiLean.S0696.bLinkGraph_connected
#print axioms KiwiLean.S0696.bRoot_adj_bLinkAVertex
#print axioms KiwiLean.S0696.bRoot_adj_bLinkDVertex
#print axioms KiwiLean.S0696.bLinkAVertex_adj_bLinkDVertex_iff
#print axioms KiwiLean.S0696.bLinkMap_injective
#print axioms KiwiLean.S0696.bLinkMap_surjective
#print axioms KiwiLean.S0696.bLinkIso
#print axioms KiwiLean.S0696.actualBLinkWalk_isHamiltonianCycle
#print axioms KiwiLean.S0696.actualBLinkWalk_length
#print axioms KiwiLean.S0696.induced_bNeighborGraph_connected
#print axioms KiwiLean.S0696.s0696_induced_neighborSet_hamiltonianCycle
#print axioms KiwiLean.S0696.coordWithSumSuccEquiv
#print axioms KiwiLean.S0696.card_coordWithSum_succ
#print axioms KiwiLean.S0696.card_coordWithSum
#print axioms KiwiLean.S0696.card_vertex
#print axioms KiwiLean.S0696.card_s0696Vertex
#print axioms KiwiLean.S0696.card_s0696Graph_vertex
#print axioms KiwiLean.S0696.mem_eraseIdx_or_eq_getElem
#print axioms KiwiLean.S0696.GraySwapPair.disjoint
#print axioms KiwiLean.S0696.exists_surviving_graySwapPair
#print axioms KiwiLean.S0696.GraySwapPair.sub_eq
#print axioms KiwiLean.S0696.exists_surviving_mod_unit_difference
#print axioms KiwiLean.S0696.zero_sum_eq_sum_unit_sub
#print axioms KiwiLean.S0696.unit_sub_mem_grayDiffClosure
#print axioms KiwiLean.S0696.zero_sum_mem_grayDiffClosure
#print axioms KiwiLean.S0696.diffReach_of_mem_grayDiffClosure
#print axioms KiwiLean.S0696.aRoot_reachable_aRoot
#print axioms KiwiLean.S0696.exists_aRoot_reachable
#print axioms KiwiLean.S0696.s0696Graph_connected
#print axioms KiwiLean.S0696.card_neighborSet_aRoot
#print axioms KiwiLean.S0696.card_neighborSet_bRoot
#print axioms KiwiLean.S0696.card_neighborSet_dRoot
#print axioms KiwiLean.S0696.degree_s0696Graph_vertex
#print axioms KiwiLean.S0696.card_edge_s0696Graph
#print axioms KiwiLean.S0696.orderedTriangleFinset_is3Clique
#print axioms KiwiLean.S0696.exists_validOrderedTriangle_of_is3Clique
#print axioms KiwiLean.S0696.orderedTriangle_eq_of_finset_eq
#print axioms KiwiLean.S0696.validOrderedTriangleCliqueEquiv
#print axioms KiwiLean.S0696.validOrderedTriangleParamsEquiv
#print axioms KiwiLean.S0696.card_validOrderedTriangle
#print axioms KiwiLean.S0696.is3Clique_iff_exists_validOrderedTriangle
#print axioms KiwiLean.S0696.card_cliqueFinset_s0696Graph
#print axioms KiwiLean.S0696.next_prev
#print axioms KiwiLean.S0696.prev_next
#print axioms KiwiLean.S0696.ad_edge_orientation_root
#print axioms KiwiLean.S0696.ab_edge_orientation_root
#print axioms KiwiLean.S0696.bd_edge_orientation_root
#print axioms KiwiLean.S0696.ad_edge_orientation
#print axioms KiwiLean.S0696.ab_edge_orientation
#print axioms KiwiLean.S0696.bd_edge_orientation
#print axioms KiwiLean.S0696.s0696_edge_orientation
#print axioms KiwiLean.S0696.s0696_euler_genus_algebra
#print axioms KiwiLean.S0696.s0696_genus_factorial_formula
#print axioms KiwiLean.S0696.s0696_cliqueFree_four
#print axioms KiwiLean.S0696.s0696_combinatorial_surface_data
#print axioms KiwiLean.S0696.s0696_exp_density_factor
#print axioms KiwiLean.S0696.s0696_factorial_lower
#print axioms KiwiLean.S0696.s0696_density_core
#print axioms KiwiLean.S0696.s0696_density_exp_bound
#print axioms KiwiLean.S0696.s0696_density_exp_bound_counts
#print axioms KiwiLean.S0696.s0696_log_le_half
#print axioms KiwiLean.S0696.s0696_parameter_log_bound
#print axioms KiwiLean.S0696.s0696_one_lt_log_count
#print axioms KiwiLean.S0696.s0696_density_ranked_exp_bound_counts
#print axioms KiwiLean.S0696.stellarGraph
#print axioms KiwiLean.S0696.degree_stellar_none
#print axioms KiwiLean.S0696.card_edgeFinset_stellar
#print axioms KiwiLean.S0696.cliqueFree_four_stellar
#print axioms KiwiLean.S0696.s0696_stellar_data
#print axioms KiwiLean.S0696.s0696_stellar_counts
