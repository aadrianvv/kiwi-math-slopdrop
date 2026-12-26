import KiwiLean.S0047.Finite26PhysicalBriefTransfer
import KiwiLean.S0047.Finite26PhysicalBriefAll
import KiwiLean.S0047.Finite26SourceTraceComplete
import KiwiLean.S0047.Finite26SuffixComplete

/-! The 2,149-class complement to the earlier prefix closes 830 new
non-boundary target shapes. The tableau, not just its purported output row,
indexes each actual symmetric and exterior multiplicity. -/

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

theorem suffix_actual (a : Tableau 26 (finiteSource 16)) {μ : YoungDiagram}
    (t : Tableau 26 μ) (hr : ExteriorRequired μ) (h7 : 6 < μ.colLen 0)
    (h23 : μ.colLen 0 < 23) (hgap : μ.rowLen 0 < max 2 (μ.rowLen 1)+4)
    (mem : μ.rowLens ∈ (NativeWeights.quickPartitionRows 26 26).drop 287) :
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  have h34 : NativeSuffix.limit μ.rowLens ≤ 34 :=
    of_decide_eq_true (List.all_eq_true.mp budget34 μ.rowLens mem)
  apply of_brief_cell a t hr h7 h23 hgap (SourceTrace.full_source_row a) (by omega)
  change NativeSuffix.targetFor NativeSuffix.fitted μ.rowLens = true
  rw [NativeSuffix.fitted_eq]
  exact List.all_eq_true.mp NativeSuffix.all_tr μ.rowLens mem

#print axioms suffix_actual
end
end KiwiLean.S0047.FiniteAtlas26.Physical
