import KiwiLean.R033.ClipStandard
/-! Along the actual dyadic scales, a jointly sampled standardized
replacement retains all moments needed by smoothing and by the fourth
maximal estimate. The residual needs only the given log moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal ProbabilityTheory Topology
theorem bounded_innovation_moments (ν:Measure ℝ) [IsProbabilityMeasure ν] (Z:ℝ→ℝ) (M:Measurable Z)
    {A:ℝ} (_nonneg:0≤A) (bound:∀x,|Z x|≤A) (second:(∫x,Z x^2 ∂ν)=1):
    (∫x,|Z x|^3 ∂ν)≤A ∧ (∫x,Z x^4 ∂ν)≤A^2:=by
  have H:MemLp Z 2 ν:=MemLp.of_bound M.aestronglyMeasurable A (ae_of_all _ bound)
  have th(x:ℝ):|Z x|^3≤A*Z x^2:=by
    rw [pow_succ,sq_abs,mul_comm (Z x^2)]
    exact mul_le_mul_of_nonneg_right (bound x) (sq_nonneg _)
  have fo(x:ℝ):Z x^4 ≤ A^2*Z x^2:=by
    have q:=pow_le_pow_left₀ (abs_nonneg _) (bound x) 2
    rw [sq_abs] at q
    nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (Z x))]
  have m3:=integral_mono_of_nonneg (μ:=ν) (f:=fun x=>|Z x|^3) (ae_of_all _ (fun _=>by positivity))
    (H.integrable_sq.const_mul A) (ae_of_all _ th)
  have m4:=integral_mono_of_nonneg (μ:=ν) (f:=fun x=>Z x^4) (ae_of_all _ (fun _=>by positivity))
    (H.integrable_sq.const_mul (A^2)) (ae_of_all _ fo)
  rw [integral_const_mul,second,mul_one] at m3 m4
  exact ⟨m3,m4⟩

theorem dyadic_standardized_innovation (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν) (H0:(∫x,x ∂ν)=0) (H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ} (hg:0≤γ) (mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν) (i:ℕ)
    (small:((∫x,momentLoad (fun x:ℝ=>x) γ x ∂ν)/(log 2/8)^γ)/((i:ℝ)+1)^γ≤3/8):
    ∃Z:ℝ→ℝ, Measurable Z ∧ (∀x,|Z x|≤4*exp (blockLog i)) ∧ (∫x,Z x ∂ν)=0 ∧
      (∫x,Z x^2 ∂ν)=1 ∧ (∫x,|Z x|^3 ∂ν)≤4*exp (blockLog i) ∧ (∫x,Z x^4 ∂ν)≤(4*exp (blockLog i))^2 ∧
      (∫x,(x-Z x)^2 ∂ν)≤6*(((∫x,momentLoad (fun x:ℝ=>x) γ x ∂ν)/(log 2/8)^γ)/((i:ℝ)+1)^γ):=by
  let A:=exp (blockLog i)
  have direct(x:ℝ):tailValue A x=x-clipped (fun y:ℝ=>y) A x:=tailValue_clip (fun y:ℝ=>y) A x
  have T:(∫x,(tailValue A x)^2 ∂ν)≤((∫x,momentLoad (fun x:ℝ=>x) γ x ∂ν)/(log 2/8)^γ)/((i:ℝ)+1)^γ:=by
    calc
      _ = ∫x,(x-clipped (fun y:ℝ=>y) A x)^2 ∂ν:=by apply integral_congr_ae;exact ae_of_all _ (fun x=>congrArg (fun z:ℝ=>z^2) (direct x))
      _ ≤ _:=dyadic_tail_energy (μ:=ν) (fun x:ℝ=>x) hg mom i
  obtain ⟨Z,M,B,m,v,err⟩:=standardized_clip ν H H0 H2 (exp_pos (blockLog i)).le (T.trans small)
  obtain ⟨j,f⟩:=bounded_innovation_moments ν Z M (by positivity) B v
  exact ⟨Z,M,B,m,v,j,f,err.trans (mul_le_mul_of_nonneg_left T (by norm_num))⟩
#print axioms dyadic_standardized_innovation
end KiwiLean.R033
