import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
/-! Product- and vector-valued observations of four independent test events
have exactly the same probability.  The underlying space carrying an
original coefficient array need not itself be a fourfold product. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real Finset
open scoped ENNReal
def nestedFour {X:Type*}(A:Fin 4→Set X):Set ((X×X)×(X×X)):=
  (A 0 ×ˢ A 1) ×ˢ (A 2 ×ˢ A 3)

theorem four_box_mass {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)[IsProbabilityMeasure μ](W:Measure Y)
    (p:Y→(X×X)×(X×X))(P:MeasurePreserving p W ((μ.prod μ).prod (μ.prod μ)))
    (A:Fin 4→Set X)(m:∀i,MeasurableSet (A i)):
    W.real (p ⁻¹' nestedFour A)=(Measure.pi (fun _:Fin 4=>μ)).real (Set.univ.pi A):=by
  have ma:MeasurableSet (nestedFour A):=((m 0).prod (m 1)).prod ((m 2).prod (m 3))
  rw [show W.real (p ⁻¹' nestedFour A)=((μ.prod μ).prod (μ.prod μ)).real (nestedFour A)
         from congrArg ENNReal.toReal (P.measure_preimage ma.nullMeasurableSet)]
  simp only [nestedFour,Measure.real,Measure.prod_prod,Measure.pi_pi,Fin.prod_univ_four,mul_assoc]
#print axioms four_box_mass
end KiwiLean.R033
