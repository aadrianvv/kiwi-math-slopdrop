import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
def clockRimWrap (a b c d:Fin 6) : Fin 4 :=
  if 4≤a.val then 0 else if 4≤b.val then 1 else if 4≤c.val then 2 else if 4≤d.val then 3 else 0

def rimDirection : Fin 6→ℤ:=![(3:ℤ),5,6,7,1,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numeric_rim_order : ∀a b c d:Fin 6,a<b→b<c→c<d→
    ∀i j:Fin 4,i<j →
    rimDirection (![a,b,c,d] (i+clockRimWrap a b c d)) <
    rimDirection (![a,b,c,d] (j+clockRimWrap a b c d)) := by
  intro a b c d ab bc cd
  fin_cases a <;> try omega
  all_goals fin_cases b <;> try omega
  all_goals fin_cases c <;> try omega
  all_goals fin_cases d <;> try omega
  all_goals decide


#print axioms numeric_rim_order
end KiwiLean.R404.Triangular.Nolin
end
