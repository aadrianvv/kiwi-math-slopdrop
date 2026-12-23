import KiwiLean.S0047.EnlargedTwoRow
import KiwiLean.S0047.StaircaseFourBoundary

/-! All two-row physical signed multiplicities have the ranked support at the
actual prescribed self-conjugate witness in every degree n≥65. -/
namespace KiwiLean.S0047
open OAI.Saxl

theorem all_large_two_row_boundary (n : ℕ) (hn : 65≤n) {μ : YoungDiagram}
    (t : Tableau n μ) (hr : μ.colLen 0≤2) :
    0 < signedMultiplicity (largeTableau n hn) t true ∧
      (0 < signedMultiplicity (largeTableau n hn) t false ↔ 3≤μ.rowLen 1) :=
  Shape.large_two_row_of_degree_ten (fun t h a => staircase_four_two_row_signed t h a) n hn t hr

#print axioms all_large_two_row_boundary
end KiwiLean.S0047
