import KiwiLean.R404.Dec23SixRimSort
import KiwiLean.R404.Dec23NolinRhombusWords
import KiwiLean.R404.TriangularClockThreads
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Clock
theorem neighbor_rim_direction (a:Fin 6) : rimKey 1 (neighbor a)=rimDirection a:=by fin_cases a <;> rfl

theorem native_clock_rim_order : ∀a b c d:Fin 6,a<b→b<c→c<d→
    ∀i j:Fin 4,i<j →
    rimKey 1 (neighbor (![a,b,c,d] (i+clockRimWrap a b c d))) <
    rimKey 1 (neighbor (![a,b,c,d] (j+clockRimWrap a b c d))) :=by
  intro a b c d ab bc cd i j ij
  simpa only [neighbor_rim_direction] using numeric_rim_order a b c d ab bc cd i j ij

#print axioms native_clock_rim_order
end KiwiLean.R404.Triangular.Nolin
end
