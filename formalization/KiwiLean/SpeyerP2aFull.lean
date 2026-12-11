module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedPositive

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Matroid Polynomial

variable {E : Type*} [Finite E]

/-- Speyer's quadratic coefficient, for the g-polynomial obtained from the
Fink–Speyer basis-cone Laurent formula: nonnegativity in arbitrary rank
and monotonicity on connected minors of size at least two. -/
theorem speyer_p2a_quadratic (E : Type*) [Finite E] :
    (∀ M : Matroid E, 0 ≤ (actualG M).coeff 2) ∧
    (∀ N M : Matroid E, N ≤m M → CircuitConnected N → CircuitConnected M →
      2 ≤ N.E.ncard → (actualG N).coeff 2 ≤ (actualG M).coeff 2) :=
  actual_p2a_assembly Cells.fss_positive_rebuilt

/-- The superadditive quadratic step when deletion and contraction both stay connected. -/
theorem speyer_p2a_quadratic_deletion_contraction
    (M : Matroid E) {e : E} (hM : CircuitConnected M) (hsize : 2 < M.E.ncard)
    (he : e ∈ M.E) (hD : CircuitConnected (M ＼ {e})) (hK : CircuitConnected (M ／ {e})) :
    (actualG (M ＼ {e})).coeff 2 + (actualG (M ／ {e})).coeff 2 ≤ (actualG M).coeff 2 :=
  connected_mixed_quadratic_of_FSS actualG actualG_FSSDiagonal Cells.fss_positive_rebuilt
    M hM hsize he hD hK

#print axioms speyer_p2a_quadratic
end KiwiLean.Speyer.Structure
