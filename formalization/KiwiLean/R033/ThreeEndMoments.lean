import KiwiLean.R033.ThreeReplicaPosterior
import KiwiLean.R033.ThreeOrderingLaw
/-! Full finite coefficient vector after the two end conditionings.  A true
middle coordinate is independent; every other one uses its *own* rare
sign-conditioned row bound. There are no Gaussianity assumptions here. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

theorem three_end_point_moments {Y:Type}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W](X:Y→ℕ→ℝ)(mx:Measurable X)
    {A B:Set Y}(ma:MeasurableSet A)(mb:MeasurableSet B)(h n:ℕ)
    {C D:ℝ}(cp:0≤C)(dp:0≤D)
    (l:∀i:ℕ,i<h→(∫y in A,|X y i| ∂W)/W.real A≤C)
    (r:∀i:ℕ,i<h→(∫y in B,|X y i| ∂W)/W.real B≤C)
    (mid:∀j:ℕ,(∫y,|X y j| ∂W)≤D)(j:Fin (n+1)):
    let V:=Measure.pi fun _:Fin 3=>W
    (∫z in endsEvent A B,|wholeEndRead X n h z j| ∂V)/V.real (endsEvent A B)≤max C D:=by
  let u:=(endSite n h j).2
  let f:=fun y:Y=>if u<h then |X y u| else 0
  let m:=fun y:Y=>|X y u|
  have mm:Measurable m:=continuous_abs.measurable.comp ((measurable_pi_apply u).comp mx)
  have mf:Measurable f:=by
    by_cases H:u<h
    · simpa only [f,ite_eq_left H] using mm
    · simp only [f,ite_eq_right H];exact measurable_const
  have L:(∫y in A,f y ∂W)/W.real A≤C:=by
    by_cases H:u<h
    · simpa only [f,H,ite_true] using l u H
    · simpa only [f,ite_eq_right H,integral_zero,zero_div] using cp
  have U:(∫y in B,f y ∂W)/W.real B≤C:=by
    by_cases H:u<h
    · simpa only [f,H,ite_true] using r u H
    · simpa only [f,ite_eq_right H,integral_zero,zero_div] using cp
  have T:=ends_posterior_means W ma mb f f m mf mf mm cp cp dp L U (mid u)
  dsimp only at T ⊢
  by_cases q:j.val<h
  · have t:=T.1.trans (le_max_left C D)
    simpa only [wholeEndRead,f,u,endSite,ite_eq_left q] using t
  · by_cases s:n-j.val<h
    · have t:=T.2.1.trans (le_max_left C D)
      simpa only [wholeEndRead,f,u,endSite,ite_eq_right q,ite_eq_left s] using t
    · have t:=T.2.2.trans (le_max_right C D)
      simpa only [wholeEndRead,m,u,endSite,ite_eq_right q,ite_eq_right s] using t

#print axioms three_end_point_moments
end KiwiLean.R033
