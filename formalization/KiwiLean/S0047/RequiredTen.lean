import KiwiLean.S0047.FiniteTenChecks
import KiwiLean.S0047.FiniteSources
import KiwiLean.S0047.RankedReduction

namespace KiwiLean.S0047
open YoungDiagram OAI.Saxl

theorem finiteSource_zero_rows : (finiteSource 0).rowLens = [4,3,2,1] := by
  change (ofRowLens (finiteSourceRows 0) _).rowLens = [4,3,2,1]
  rw [rowLens_ofRowLens_eq_self (by decide : ∀ x ∈ finiteSourceRows 0, 0 < x)]
  rfl

theorem exteriorRequired_not_exceptionTen (μ : YoungDiagram) (h : ExteriorRequired μ) :
    μ.rowLens ∉ exteriorExceptionsTen := by
  rintro hx
  simp only [exteriorExceptionsTen,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with hh|hh|hh|hh
  · apply h.1
    rw [←length_rowLens,hh]; rfl
  · apply h.2.2
    constructor
    · rw [←length_rowLens,hh]; rfl
    · rw [←readRow_rowLens,hh]; decide
  · apply h.2.2
    constructor
    · rw [←length_rowLens,hh]; rfl
    · rw [←readRow_rowLens,hh]; decide
  · apply h.2.1
    rw [←readRow_rowLens,hh]; decide

#print axioms finiteSource_zero_rows
#print axioms exteriorRequired_not_exceptionTen
end KiwiLean.S0047
