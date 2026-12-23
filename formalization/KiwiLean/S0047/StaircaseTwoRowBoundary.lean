import KiwiLean.S0047.TwoRowFiniteInputs
import KiwiLean.S0047.StaircaseFourBoundary
import KiwiLean.S0047.RectangleTwelve

/-! All two-row nonexceptional staircase targets in both physical exchange sectors,
at every level ≥8. All four finite inputs use the exact class-sum/Specht bridge. -/
namespace KiwiLean.S0047
open OAI.Saxl

theorem staircase_two_row_boundary (m : ℕ) (hm : 8≤m) {μ : YoungDiagram}
    (t : Tableau (staircase m).card μ) (h₂ : μ.colLen 0≤2) (hj : 3≤μ.rowLen 1)
    (a : Tableau (staircase m).card (staircase m)) :
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false :=
  Shape.boundary_with_finite_ranks (fun t hr a => staircase_four_two_row_signed t hr a)
    (fun a t ha ht => (rectangle_eight_ordinary a t ha ht).2.2.symm ▸ Nat.zero_lt_one)
    (fun a t ha ht => (rectangle_twelve_ordinary a t ha ht).2.2.symm ▸ Nat.zero_lt_one)
    m hm t h₂ hj a

#print axioms staircase_two_row_boundary
end KiwiLean.S0047
