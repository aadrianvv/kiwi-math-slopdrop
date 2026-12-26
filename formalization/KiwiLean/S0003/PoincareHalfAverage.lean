import KiwiLean.S0003.PoincareHalfSlice
/-! Average the genuine midpoint derivative bound first in the variable
whose affine Jacobian stays nonsingular. The constant is uniform in
the other endpoint, including points on the chart boundary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem half_ball_average (μ:Measure H) [μ.IsAddHaarMeasure] (a:H) {R:ℝ} (rp:0≤R)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D)
    {y:H} (hy:y∈closedBall a R):
    (∫x in closedBall a R,(F (segmentRead x y (1/2))-F x)^2 ∂μ) ≤
      (R^2*2^Module.finrank ℝ H)*(∫p in closedBall a R,‖D p‖^2 ∂μ) :=by
  let C:=closedBall a R
  let T:=Ioc (0:ℝ) (1/2)
  let g:=fun x:H=>‖D x‖^2
  let f:=fun x:H=>fun t:ℝ=>g (segmentRead x y t)
  let E:=∫p in C,g p ∂μ
  let K:ℝ:=2^Module.finrank ℝ H
  have cmp:IsCompact C:=isCompact_closedBall _ _
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have gc:Continuous g:=dc.norm.pow _
  have ff:Continuous (Function.uncurry f):=by
    change Continuous (fun z:H×ℝ=>g (z.1+z.2 • (y-z.1)))
    fun_prop
  have ih:Integrable (Function.uncurry f) ((μ.restrict C).prod (volume.restrict T)):=by
    rw [Measure.prod_restrict]
    exact (ff.continuousOn.integrableOn_compact (μ:=μ.prod volume) (cmp.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1/2)))).mono_set
      (fun p h=>⟨h.1,h.2.1.le,h.2.2⟩)
  have hi:IntegrableOn (fun x:H=>(F (segmentRead x y (1/2))-F x)^2) C μ:=by
    apply ContinuousOn.integrableOn_compact cmp
    apply Continuous.continuousOn
    unfold segmentRead
    fun_prop
  have ht:(0:ℝ)≤1/2:=by norm_num
  have co:=(setIntegral_mono_on hi (ih.integral_prod_left.const_mul (2*R^2)) (show MeasurableSet C from measurableSet_closedBall) (fun x hx=>by
    have d:‖y-x‖≤2*R:=by
      have tr:=dist_triangle y a x
      rw [dist_comm a x,dist_eq_norm y x] at tr
      linarith only [tr,mem_closedBall.mp hy,mem_closedBall.mp hx]
    have z:=half_segment_energy F D hd dc x y
    rw [intervalIntegral.integral_of_le ht] at z
    have w:(1/2:ℝ)*‖y-x‖^2≤2*R^2:=by
      nlinarith only [(sq_le_sq₀ (norm_nonneg _) (by linarith : 0≤2*R)).mpr d]
    exact z.trans (mul_le_mul_of_nonneg_right w (integral_nonneg (fun _=>sq_nonneg _)))))
  change _ ≤ ∫x in C,(2*R^2)*(∫t in T,f x t) ∂μ at co
  rw [integral_const_mul,integral_integral_swap ih] at co
  have hi2:IntegrableOn (fun t:ℝ=>∫x in C,f x t ∂μ) T volume:=ih.integral_prod_right
  have k:(∫t in T,(∫x in C,f x t ∂μ)) ≤ (1/2:ℝ)*(K*E):=by
    have u:=setIntegral_mono_on hi2 (integrableOn_const (s:=T) (μ:=volume) (C:=K*E) (show volume T≠⊤ from measure_Ioc_lt_top.ne)) measurableSet_Ioc
      (fun t h=>half_slice_energy μ a R g gc (fun _=>sq_nonneg _) hy h.1.le h.2)
    simpa only [Function.uncurry,setIntegral_const,T,Real.volume_real_Ioc_of_le ht,sub_zero,smul_eq_mul] using u
  exact co.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by dsimp only [K,E,g];ring))

#print axioms half_ball_average
end KiwiLean.S0003
