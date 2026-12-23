import KiwiLean.S0047.RectangleChecks
import KiwiLean.S0047.SmallHookLift
namespace KiwiLean.S0047
open OAI.Saxl

theorem signedRank_of_quickNumerator {n N : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (F : RowEvaluator) (hF : RowEvaluatorCorrect N F) (hn : n≤N) (p : Bool) (k : ℕ)
    (he : quickRowNumerator n F α.rowLens μ.rowLens p = (2 * n.factorial : ℤ)*k) :
    signedMultiplicity a t p = k := by
  have hh := rowNumerator_eq_signedMultiplicity a t p F (hF.genuine hn a) (hF.genuine hn t)
  rw [←quickRowNumerator_eq,he] at hh
  have h : (k : ℤ)=signedMultiplicity a t p := mul_left_cancel₀ (by positivity : (2*n.factorial:ℤ) ≠ 0) hh
  exact_mod_cast h.symm
#print axioms signedRank_of_quickNumerator
end KiwiLean.S0047
