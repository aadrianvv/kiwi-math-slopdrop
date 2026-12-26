import KiwiLean.S0047.Middle27SparseEdge
import KiwiLean.S0047.FiniteTwentySevenEdges
import KiwiLean.S0047.Middle27CompactRect21

/-! Degree 27 using the true 336-value sparse target bill and the degree-21
rectangle donor. No nonidentity source character is requested. -/
namespace KiwiLean.S0047.Middle27Sparse
open Finset YoungDiagram OAI.Saxl Shape Middle27Genuine FiniteCore.TwentySeven TargetSquareFibers
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem true_edge : Edge := by
  intro μ t eq p
  let a := canonicalTableau _ (finiteSource_card 17)
  have shape : (finiteSource 17).rowLens=sourceRows := by
    change (ofRowLens (finiteSourceRows 17) _).rowLens = sourceRows
    rw [rowLens_ofRowLens_eq_self (by decide : ∀ x ∈ finiteSourceRows 17, 0 < x)]
    rfl
  exact Occurs.from_one a t (true_two_column a t shape (finiteSource_self_conjugate 17) eq p)

theorem degree_27_optimal (a : Tableau 27 (finiteSource 17)) : OptimalSplitSource a :=
  degree_27_of_edges Middle21Rectangle.rectangle true_edge a

#print axioms degree_27_optimal
end
end KiwiLean.S0047.Middle27Sparse
