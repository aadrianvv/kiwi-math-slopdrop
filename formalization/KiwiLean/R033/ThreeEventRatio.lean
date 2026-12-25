import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
/-! Product conditioning of two genuine coupled ends plus an independent
middle. This exact identity works for zero or positive survival mass,
with no conditional independence postulate about the signs within an end. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real Finset
open scoped ENNReal
def threeConditions {Y:Type}(A B C:Set Y):Set (Fin 3→Y):={z|z 0∈A ∧ z 1∈B ∧ z 2∈C}
theorem three_event_mass {Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (A B C:Set Y):
    (Measure.pi fun _:Fin 3=>W).real (threeConditions A B C)=W.real A*W.real B*W.real C:=by
  let X:Fin 3→Set Y:=![A,B,C]
  have E:threeConditions A B C=Set.univ.pi X:=by
    ext z
    constructor
    · rintro ⟨a,b,c⟩ i _
      fin_cases i
      · exact a
      · exact b
      · exact c
    · intro h
      exact ⟨h 0 (mem_univ _),h 1 (mem_univ _),h 2 (mem_univ _)⟩
  rw [E,Measure.real,Measure.pi_pi,Fin.prod_univ_three]
  change (W A * W B * W C).toReal = (W A).toReal * (W B).toReal * (W C).toReal
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul]
theorem three_event_ratio {Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (A B S T C:Set Y):
    let V:=Measure.pi fun _:Fin 3=>W
    V.real (threeConditions A B univ∩threeConditions S T C)/V.real (threeConditions A B univ)=
      (W.real (A∩S)/W.real A)*(W.real (B∩T)/W.real B)*W.real C:=by
  have E:threeConditions A B univ∩threeConditions S T C=threeConditions (A∩S) (B∩T) C:=by
    ext z
    constructor
    · rintro ⟨⟨a,b,_⟩,s,t,c⟩;exact ⟨⟨a,s⟩,⟨b,t⟩,c⟩
    · rintro ⟨⟨a,s⟩,⟨b,t⟩,c⟩;exact ⟨⟨a,b,mem_univ _⟩,s,t,c⟩
  dsimp only
  rw [E,three_event_mass,three_event_mass,probReal_univ,mul_one]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms three_event_ratio
end KiwiLean.R033
