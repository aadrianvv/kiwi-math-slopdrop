import KiwiLean.R404.Dec23SpatialTestCount
/-! An arbitrary finitely observable signed root statistic only needs an
L² bound on its one observation core. The outer window may be large: its
total macroscopic mass occurs only linearly, so a first moment suffices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory
open scoped ENNReal Topology Classical BigOperators

theorem outer_arm_count_first (p:Icc (0:ℝ) 1)(W:Finset Site)(L:ℕ){k K:ℝ}(kp:0≤k)
    (arms:∀x∈W,(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent)):
    (∫ω,k*(fullPlaneArmCount W L ω:ℝ) ∂siteLaw p)≤k*((W.card:ℝ)*(K*(L:ℝ)^(-armExponent))):=by
  rw [integral_const_mul,integral_fullPlaneArmCount]
  apply mul_le_mul_of_nonneg_left _ kp
  exact (Finset.sum_le_sum arms).trans_eq (by simp)

theorem inner_arm_dominated_second (p:Icc (0:ℝ) 1)(center:Site){t:ℕ}(tp:0<t){k K:ℝ}(K0:0≤K)
    (arms:∀x:Site,∀L:ℕ,0<L→L≤3*t→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    (X:Config→ℝ)(Xm:Measurable X)(nn:∀ω,0≤X ω)
    (dom:∀ω,X ω≤k*(fullPlaneArmCount (reservoirCore center t) (3*t) ω:ℝ)):
    Integrable (fun ω=>X ω^2) (siteLaw p) ∧ (∫ω,X ω^2 ∂siteLaw p)≤
      coreSecondConstant K*(k*(t:ℝ)^volumeExponent)^2:=by
  let I:=reservoirCore center t
  let Y:=fun ω=>(fullPlaneArmCount I (3*t) ω:ℝ)
  have yn (ω:Config):0≤Y ω:=Nat.cast_nonneg _
  have Iy:=bounded_spatial_sq_integrable p I Y (measurable_fullPlaneArmCount_real I (3*t)) yn
    (fun ω=>by dsimp only [Y,fullPlaneArmCount];exact_mod_cast Finset.card_filter_le _ _)
  have bound (ω:Config):X ω^2≤k^2*Y ω^2:=by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (nn ω) (dom ω) 2
  have IX:Integrable (fun ω=>X ω^2) (siteLaw p):=by
    apply (Iy.const_mul (k^2)).mono' (Xm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact bound ω
  refine ⟨IX,?_⟩
  calc _≤∫ω,k^2*Y ω^2 ∂siteLaw p:=integral_mono IX (Iy.const_mul _) bound
       _=k^2*(∫ω,Y ω^2 ∂siteLaw p):=integral_const_mul ..
       _≤k^2*(coreSecondConstant K*((t:ℝ)^volumeExponent)^2):=
          mul_le_mul_of_nonneg_left (integral_reservoirCore_armCount_sq_upper p center tp K0 arms) (sq_nonneg _)
       _= _:=by ring

#print axioms outer_arm_count_first
#print axioms inner_arm_dominated_second
end KiwiLean.R404.Triangular.RecordCross
end
