import KiwiLean.R033.ThreeReplicaPosterior
/-! A sum of two marked-end budgets and one untouched middle budget is
priced under product conditioning by their two posterior means and one
ordinary mean. Zero-mass conditioning is included in the inequalities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem three_observation_sum {Y:Type}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W](f m:Y→ℝ)(If:Integrable f W)(Im:Integrable m W)
    (mf:Measurable f)(mm:Measurable m)(K:ℝ):
    let V:=Measure.pi fun _:Fin 3=>W
    let D:=fun z:Fin 3→Y=>(1+K)*(f (z 0)+f (z 1))+m (z 2)
    Integrable D V ∧ ∀(A B:Set Y),MeasurableSet A→MeasurableSet B→0≤K→∀a b:ℝ,0≤a→0≤b→
      ((∫y in A,f y ∂W)/W.real A)≤a→((∫y in B,f y ∂W)/W.real B)≤a→(∫y,m y ∂W)≤b→
      (∫z in endsEvent A B,D z ∂V)/V.real (endsEvent A B)≤2*(1+K)*a+b:=by
  let V:=Measure.pi fun _:Fin 3=>W
  have P(i:Fin 3):MeasurePreserving (fun z:Fin 3→Y=>z i) V W:=measurePreserving_eval _ i
  let f₀:=fun z:Fin 3→Y=>f (z 0)
  let f₁:=fun z:Fin 3→Y=>f (z 1)
  let m₂:=fun z:Fin 3→Y=>m (z 2)
  have I₀:Integrable f₀ V:=(P 0).hasLaw.integrable_comp If
  have I₁:Integrable f₁ V:=(P 1).hasLaw.integrable_comp If
  have I₂:Integrable m₂ V:=(P 2).hasLaw.integrable_comp Im
  refine ⟨((I₀.add I₁).const_mul _).add I₂,?_⟩
  intro A B ma mb kp a b a0 b0 l r c
  let E:=endsEvent A B
  have X:=ends_posterior_means W ma mb f f m mf mf mm a0 a0 b0 l r c
  change (∫z in E,(1+K)*(f₀ z+f₁ z)+m₂ z ∂V)/V.real E≤_
  rw [integral_add (f:=fun z=>(1+K)*(f₀ z+f₁ z)) (g:=m₂) ((I₀.integrableOn.add I₁.integrableOn).const_mul _) I₂.integrableOn,
      integral_const_mul,integral_add I₀.integrableOn I₁.integrableOn]
  have L':(∫z in E,f₀ z ∂V)/V.real E≤a:=X.1
  have R':(∫z in E,f₁ z ∂V)/V.real E≤a:=X.2.1
  have M':(∫z in E,m₂ z ∂V)/V.real E≤b:=X.2.2
  calc _ = (1+K)*((∫z in E,f₀ z ∂V)/V.real E+(∫z in E,f₁ z ∂V)/V.real E)+(∫z in E,m₂ z ∂V)/V.real E:=by ring
       _ ≤ (1+K)*(a+a)+b:=add_le_add (mul_le_mul_of_nonneg_left (add_le_add L' R') (by linarith only [kp])) M'
       _ = _:=by ring
#print axioms three_observation_sum
end KiwiLean.R033
