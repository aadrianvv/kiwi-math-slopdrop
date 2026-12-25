import KiwiLean.S0047.EnlargedTenOptimal
import KiwiLean.S0047.EnlargedAdaptiveElevenActual
import KiwiLean.S0047.EnlargedAdaptiveFourteenActual
import KiwiLean.S0047.EnlargedAdaptiveEightIndices
import KiwiLean.S0047.EnlargedMarkedHighNonhook

/-! Every degree from sixty-five. The same prescribed large tableau
has both exchange multiplicities at every required label, together
with the exact exceptional occurrences and ordinary universality. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl

theorem large_witness_complete (n : ℕ) (hn : 65 ≤ n) :
    OptimalSplitSource (largeTableau n hn) := by
  have lower := parityIndex_ge_ten hn
  by_cases ten : parityIndex n = 10
  · exact ten_index_optimal n hn ten
  by_cases twelve : parityIndex n = 12
  · exact twelve_index_optimal n hn twelve
  apply optimal_of_high_nonhooks n hn
  by_cases eleven : parityIndex n = 11
  · exact Adaptive.eleven_high_nonhooks n hn eleven
  by_cases fourteen : parityIndex n = 14
  · exact Adaptive.fourteen_high_nonhooks n hn fourteen
  by_cases high : 22 ≤ parityIndex n
  · exact Marked.large_nonhook_high_at_index n hn high
  exact Adaptive.eight_high_nonhooks n hn (by omega)

theorem split_square_from_sixty_five (n : ℕ) (hn : 65 ≤ n) :
    ∃ (α : YoungDiagram) (a : Tableau n α), OptimalSplitSource a :=
  ⟨largeDiagram n hn,largeTableau n hn,large_witness_complete n hn⟩

#print axioms large_witness_complete
#print axioms split_square_from_sixty_five
end
end KiwiLean.S0047
