import KiwiLean.R033.IndependentPosterior
import KiwiLean.R033.PhysicalNoiseCoordinates
/-! Product conditioning bounds both true end replicas at their local
rare-event price and the untouched middle word at its ordinary price.
The statement also covers probability-zero barriers. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
def endsEvent {Y:Type}(A B:Set Y):Set (Fin 3→Y):={z|z 0∈A ∧ z 1∈B}
theorem ends_posterior_means {Y:Type}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W]{A B:Set Y}(ma:MeasurableSet A)(mb:MeasurableSet B)
    (f g h:Y→ℝ)(mf:Measurable f)(mg:Measurable g)(mh:Measurable h)
    {a b c:ℝ}(a0:0≤a)(b0:0≤b)(c0:0≤c)
    (hf:(∫x in A,f x ∂W)/W.real A≤a)(hg:(∫x in B,g x ∂W)/W.real B≤b)(hh:(∫x,h x ∂W)≤c):
    let V:=Measure.pi fun _:Fin 3=>W
    let E:=endsEvent A B
    ((∫z in E,f (z 0) ∂V)/V.real E≤a) ∧ ((∫z in E,g (z 1) ∂V)/V.real E≤b) ∧
       ((∫z in E,h (z 2) ∂V)/V.real E≤c):=by
  let V:=Measure.pi fun _:Fin 3=>W
  have P:=first_two_of_three W
  have left:=independent_posterior_left P ma mb f mf a0 hf
  have S:MeasurePreserving (fun z:Fin 3→Y=>(z 1,z 0)) V (W.prod W):=Measure.measurePreserving_swap.comp P
  have right:=independent_posterior_left S mb ma g mg b0 hg
  have T:MeasurePreserving (fun z:Fin 3→Y=>(z 2,(z 0,z 1))) V (W.prod (W.prod W)):=
    Measure.measurePreserving_swap.comp
      (((measurePreserving_finTwoArrow W).prod (MeasurePreserving.id W)).comp (reserveLast_law W 2))
  have own:(∫x in univ,h x ∂W)/W.real univ≤c:=by simpa using hh
  have mid:=independent_posterior_left T MeasurableSet.univ (ma.prod mb) h mh c0 own
  have er:(fun z:Fin 3→Y=>(z 1,z 0)) ⁻¹' (B×ˢ A)=endsEvent A B:=by ext z;exact and_comm
  have em:(fun z:Fin 3→Y=>(z 2,(z 0,z 1))) ⁻¹' (univ×ˢ (A×ˢ B))=endsEvent A B:=by ext z;change (True ∧ (z 0∈A ∧ z 1∈B)) ↔ (z 0∈A ∧ z 1∈B);exact ⟨And.right,fun x=>⟨True.intro,x⟩⟩
  rw [er] at right
  rw [em] at mid
  exact ⟨left,right,mid⟩
#print axioms ends_posterior_means
end KiwiLean.R033
