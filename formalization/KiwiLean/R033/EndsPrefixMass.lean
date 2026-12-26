import KiwiLean.R033.ThreeReplicaPosterior
import KiwiLean.R033.ThreeEventRatio
/-! Testing one original prefix under all four sign constraints costs no
more than testing it on its own coupled end, even for zero denominator. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem ends_one_prefix {Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (A B S:Set Y)(rev:Bool):
    let V:=Measure.pi fun _:Fin 3=>W
    let C:=if rev then B else A
    V.real (endsEvent A B∩(fun z:Fin 3→Y=>if rev then z 1 else z 0) ⁻¹' S)/V.real (endsEvent A B)≤
      W.real (C∩S)/W.real C:=by
  have e:endsEvent A B=threeConditions A B Set.univ:=by
    ext z;change (z 0∈A ∧ z 1∈B)↔z 0∈A ∧ z 1∈B ∧ z 2∈univ;simp
  cases rev with
  | false=>
    have f:endsEvent A B∩(fun z:Fin 3→Y=>z 0) ⁻¹' S=threeConditions (A∩S) B Set.univ:=by
      ext z;change ((z 0∈A ∧ z 1∈B) ∧ z 0∈S)↔(z 0∈A ∧ z 0∈S) ∧ z 1∈B ∧ z 2∈univ;simp only [mem_univ,and_true];tauto
    change (Measure.pi fun _:Fin 3=>W).real (endsEvent A B∩(fun z:Fin 3→Y=>z 0) ⁻¹' S)/(Measure.pi fun _:Fin 3=>W).real (endsEvent A B)≤W.real (A∩S)/W.real A
    rw [f,e]
    simp only [three_event_mass,probReal_univ,mul_one]
    by_cases b:W.real B=0
    · simp [b,div_nonneg measureReal_nonneg measureReal_nonneg]
    · rw [mul_div_mul_right _ _ b]
  | true=>
    have f:endsEvent A B∩(fun z:Fin 3→Y=>z 1) ⁻¹' S=threeConditions A (B∩S) Set.univ:=by
      ext z;change ((z 0∈A ∧ z 1∈B) ∧ z 1∈S)↔z 0∈A ∧ (z 1∈B ∧ z 1∈S) ∧ z 2∈univ;simp only [mem_univ,and_true];tauto
    change (Measure.pi fun _:Fin 3=>W).real (endsEvent A B∩(fun z:Fin 3→Y=>z 1) ⁻¹' S)/(Measure.pi fun _:Fin 3=>W).real (endsEvent A B)≤W.real (B∩S)/W.real B
    rw [f,e]
    simp only [three_event_mass,probReal_univ,mul_one]
    by_cases a:W.real A=0
    · simp [a,div_nonneg measureReal_nonneg measureReal_nonneg]
    · rw [mul_div_mul_left _ _ a]
#print axioms ends_one_prefix
end KiwiLean.R033
