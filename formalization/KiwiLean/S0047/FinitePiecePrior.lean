import KiwiLean.S0047.FinitePrefixDonor
import KiwiLean.S0047.FiniteOff25

/-! Any previously solved source provides signed tiles on sufficiently
wide targets of height at least three. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000

attribute [local irreducible] finiteSource signedMultiplicity in
theorem prior_tile {i : Fin 55} (prior : Solved i) {u c : List ℕ}
    (source : finiteSourceRows i = u) (size : c.sum = i.val+10)
    (wide : 1 < (columnShape c).rowLen 0)
    (tall : 0 < (columnShape c).rowLen 2) :
    Both (rowsShape u) (columnShape c) := by
  rw [←source,source_as_rows]
  have h : 2 < (columnShape c).colLen 0 := by
    exact mem_iff_lt_colLen.mp (show (2,0) ∈ columnShape c from mem_iff_lt_rowLen.mpr tall)
  have req : ExteriorRequired (columnShape c) := by
    unfold ExteriorRequired
    omega
  let a := canonicalTableau _ (finiteSource_card i)
  let r := canonicalTableau _ ((columnShape_card c).trans size)
  have P := (prior a).double_required _ r req
  intro q
  exact Occurs.from_one a r (by cases q <;> first | exact P.1 | exact P.2)

theorem rectangle_eleven :
    Both (rowsShape [6,5,4,4,2,1]) (columnShape [11,11]) :=
  prior_tile (base25 12 (by decide) (by decide)) (by decide +kernel) (by decide)
    (by rw [columnShape_rowLen];decide) (by rw [columnShape_rowLen];decide)

#print axioms rectangle_eleven
end
end KiwiLean.S0047.FiniteCore.Pieces
