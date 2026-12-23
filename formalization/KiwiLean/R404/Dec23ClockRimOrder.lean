import KiwiLean.R404.Dec23NolinRhombusWords
import KiwiLean.R404.TriangularClockThreads
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Clock
def clockRimWrap (a b c d:Fin 6) : Fin 4 :=
  if 4≤a.val then 0 else if 4≤b.val then 1 else if 4≤c.val then 2 else if 4≤d.val then 3 else 0

/- On the physical six directions the rhombus midpoint scan starts
at south-west; its order differs from the native angular order only
by cyclic rotation, including when a pair of directions is absent. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem native_clock_rim_order : ∀a b c d:Fin 6,a<b→b<c→c<d→
    ∀i j:Fin 4,i<j →
    rimKey 1 (neighbor (![a,b,c,d] (i+clockRimWrap a b c d))) <
    rimKey 1 (neighbor (![a,b,c,d] (j+clockRimWrap a b c d))) := by
  intro a b c d ab bc cd
  fin_cases a <;> try omega
  all_goals fin_cases b <;> try omega
  all_goals fin_cases c <;> try omega
  all_goals fin_cases d <;> try omega
  all_goals decide


#print axioms native_clock_rim_order
end KiwiLean.R404.Triangular.Nolin
end
