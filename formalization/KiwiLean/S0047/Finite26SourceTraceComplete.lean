import KiwiLean.S0047.Finite26SourceTrace
import KiwiLean.S0047.Finite26RecursiveSourceComplete
import KiwiLean.S0047.Finite26SuffixAllSource

namespace KiwiLean.S0047.FiniteAtlas26.SourceTrace

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
open OAI.Saxl OAI.Saxl.Columns YoungDiagram

theorem full_source_row (a : Tableau 26 (finiteSource 16)) (g : Equiv.Perm (Fin 26)) :
    (NativeWeights.X g.cycleType : ℂ) = (spechtRep a).character g := by
  refine genuine_of_rows ?_ a g
  rw [←List.take_append_drop 287 (NativeWeights.quickPartitionRows 26 26), List.all_append]
  rw [NativePrefixMemo.prefix_all NativeSuffix.fitted_eq, NativeSuffix.all_src]
  rfl

#print axioms full_source_row

end
end KiwiLean.S0047.FiniteAtlas26.SourceTrace
