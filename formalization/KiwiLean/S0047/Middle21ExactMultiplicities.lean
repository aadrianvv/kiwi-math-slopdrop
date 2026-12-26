import KiwiLean.S0047.Middle21RawSemantic
import KiwiLean.S0047.RowMultiplicity

/-! Multiplicities themselves (not just nonzero numerators) in the two original sectors. -/
namespace KiwiLean.S0047.Middle21Rectangle
open OAI.Saxl YoungDiagram FiniteAtlas26
noncomputable section

theorem true_rectangle_multiplicities {α μ : YoungDiagram} (a : Tableau 21 α) (t : Tableau 21 μ)
    (ha : α.rowLens=[8,6,4,2,1]) (ht : μ.rowLens=[3,3,3,3,3,3,3]) (q : Bool) :
    signedMultiplicity a t q = if q then 1913 else 1928 := by
  have E := rowNumerator_eq_signedMultiplicity a t q shorterEndpoint (shorter_genuine a) (shorter_genuine t)
  rw [←short_numerator_eq,ha,ht,show [8,6,4,2,1]=NativePair21.u from rfl,
    show [3,3,3,3,3,3,3]=NativePair21.v from rfl,exact_price] at E
  have F : (21:ℕ).factorial=51090942171709440000 := by decide
  rw [F] at E
  cases q <;> simp only [Bool.false_eq_true,ite_true,ite_false] at E ⊢ <;> omega

#print axioms true_rectangle_multiplicities
end
end KiwiLean.S0047.Middle21Rectangle
