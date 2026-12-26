import KiwiLean.S0047.Finite26SourceTrace
import KiwiLean.S0047.Finite26SuffixAllSource

namespace KiwiLean.S0047.FiniteAtlas26.SourceTrace

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
open OAI.Saxl OAI.Saxl.Columns YoungDiagram

/-- On each certified nonzero source entry in the final 2,149 conjugacy classes, the
stored integer is the genuine complex character of the prescribed Specht module.
The check does not use any of the 287 initial classes or assume a value at omitted classes. -/
theorem suffix_nonzero (a : Tableau 26 (finiteSource 16)) (g : Equiv.Perm (Fin 26))
    (hm : g.partition.parts.sort (· ≥ ·) ∈ (NativeWeights.quickPartitionRows 26 26).drop 287)
    (hn : NativeWeights.X g.cycleType ≠ 0) :
    (NativeWeights.X g.cycleType : ℂ) = (spechtRep a).character g := by
  have hc : rowCutType (g.partition.parts.sort (· ≥ ·)) = g.cycleType := by
    rw [rowCutType, Multiset.sort_eq]
    exact Equiv.Perm.filter_parts_partition_eq_cycleType
  have h := List.all_eq_true.mp NativeSuffix.all_src _ hm
  rw [predicate_eq] at h
  simp only [sourceHint, hc, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [h.resolve_left hn]
  exact (directEndpoint_correct 26).genuine le_rfl a g

#print axioms suffix_nonzero

end
end KiwiLean.S0047.FiniteAtlas26.SourceTrace
