import KiwiLean.S0002.RoundProjectionData

namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set Finset Pullback Jacobi
open scoped Interval Topology InnerProductSpace
/-- True round energy excess controls the H¹ difference from the explicitly
integrated first ellipse, summed over all actual coordinates. -/
theorem round_loop_H1 (c : RoundSpeedLoop E3) :
    (∑i : Fin 3,((∫ t in (0:ℝ)..period,(deriv (residual c i) t)^2)+
       (∫ t in (0:ℝ)..period,residual c i t^2))) ≤ (5/3:ℝ)*period*(c.speed^2-1) := by
  obtain ⟨A,B⟩ := round_parseval_data c
  have H := sum_le_sum (s:=univ) (fun (i : Fin 3) _ ↦ first_ellipse_controls_round_excess
    (component c i) (comp_ac c i) (comp_energy c i) (comp_anti c i))
  rw [←mul_sum,sum_sub_distrib,A,B] at H
  exact H.trans_eq (by ring)

private theorem Rdata (c : RoundSpeedLoop E3) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (residual c i) 0 period ∧
    MemLp (deriv (residual c i)) 2 dμ ∧ Function.Antiperiodic (residual c i) π := by
  let f := component c i
  let p := firstMode f
  let a := firstPair f
  let v := harmonic 1 (derivative 1 a)
  have pd (t : ℝ) : HasDerivAt p (v t) t := harmonic_derivative _ _ _
  have pc : ContDiff ℝ 1 p := by unfold p firstMode harmonic;fun_prop
  have vc : ContDiff ℝ 1 v := by unfold v harmonic;fun_prop
  have pa := pc.contDiffOn.absolutelyContinuousOnInterval (a:=0) (b:=period)
  have va := vc.contDiffOn.absolutelyContinuousOnInterval (a:=0) (b:=period)
  have ed : deriv (residual c i) =ᵐ[dμ] (fun t ↦ deriv f t-v t) := by
    change ∀ᵐ x ∂volume.restrict (Ioc 0 period),deriv (residual c i) x=deriv f x-v x
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(comp_ac c i).ae_differentiableAt] with x hx hx'
    have hmem : x∈uIcc 0 period := by rw [Set.uIcc_of_le (by positivity)];exact ⟨hx'.1.le,hx'.2⟩
    exact ((hx hmem).hasDerivAt.sub (pd x)).deriv
  refine ⟨(comp_ac c i).sub pa,((comp_energy c i).sub (hL2_of_ac va)).ae_eq ed.symm,?_⟩
  intro t
  change f (t+π)-harmonic 1 a (t+π)= -(f t-harmonic 1 a t)
  rw [show f (t+π)= -f t from comp_anti c i t]
  simp [harmonic,cos_add_pi,sin_add_pi];ring

/-- Uniform displacement of the actual sphere curve from its first ellipse
at every time. The constant follows from the antipodal half-period pointwise
bound and sharp Fourier coercivity, without assuming a minimizing curve. -/
theorem round_loop_uniform (c : RoundSpeedLoop E3) {t : ℝ} (ht : t∈Icc 0 period) :
    ‖c.curve t-ellipse c t‖^2 ≤ (5/12:ℝ)*period^2*(c.speed^2-1) := by
  have e (i : Fin 3) : (c.curve t-ellipse c t) i = residual c i t := by
    change c.curve t i-(cos t*(firstPair (component c i)).1+sin t*(firstPair (component c i)).2)=_
    unfold residual firstRemainder firstMode harmonic;simp [component];ring
  have each (i : Fin 3) : 4*(residual c i t)^2≤period*
      ((∫ t in (0:ℝ)..period,(deriv (residual c i) t)^2)+(∫ t in (0:ℝ)..period,residual c i t^2)) := by
    obtain ⟨A,B,C⟩ := Rdata c i
    have H := antipodal_sup (residual c i) A B C ht
    have Z := intervalIntegral.integral_nonneg (μ:=volume) (a:=(0:ℝ)) (b:=period) (by positivity)
      (fun x _ ↦ sq_nonneg (residual c i x))
    exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right Z) (by positivity))
  have H := sum_le_sum (s:=univ) (fun (i : Fin 3) _ ↦ each i)
  rw [←mul_sum,←mul_sum] at H
  have nr := round_loop_H1 c
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [e]
  have P := mul_le_mul_of_nonneg_left nr (show 0≤period by positivity)
  nlinarith only [H,P]

#print axioms round_loop_uniform

#print axioms round_loop_H1
end
end KiwiLean.S0002.Spectral
