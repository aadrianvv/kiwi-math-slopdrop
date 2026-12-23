import KiwiLean.S0047.HookData
import TauCeti.Combinatorics.Young.HookLength.Basic
namespace KiwiLean.S0047
open Finset YoungDiagram

@[simp] theorem hookAt_rowLens (μ : YoungDiagram) (c : ℕ × ℕ) : hookAt μ.rowLens c = μ.hookLength c := by
  simp [hookAt,hookLength_def,armLength_def,legLength_def]

theorem hookRowDimension_eq (μ : YoungDiagram) :
    hookRowDimension μ.rowLens = (μ.card.factorial / ∏ c ∈ μ.cells, μ.hookLength c : ℕ) := by
  have hh : YoungDiagram.cellsOfRowLens μ.rowLens = μ.cells :=
    congrArg YoungDiagram.cells (ofRowLens_to_rowLens_eq_self (μ:=μ))
  simp [hookRowDimension,hh,sum_rowLens_eq_card]

#print axioms hookRowDimension_eq
end KiwiLean.S0047
