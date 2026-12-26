import KiwiLean.S0003.BallNearEnergy
import KiwiLean.S0003.BallRayTrace
/-! Genuine local double-obstacle cost with no assumption that the smooth
test is small, or zero, on any exterior sphere. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Nontrivial H] in
theorem massRead_continuous (β:ℕ) (F:H→ℝ) (fc:Continuous F) (T:ℝ):
    Continuous (fun θ:sphere (0:H) 1=>massRead β F θ.val T) :=by
  let f:=fun (θ:sphere (0:H) 1) (r:ℝ)=>r^(β+1)*(F (r • θ.val))^2
  have ct:Continuous f.uncurry:=by unfold Function.uncurry f; fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ct 0 T

theorem actual_origin_mass (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (fc:Continuous F) {T:ℝ} (t0:0≤T) :
    (∫x in closedBall (0:H) T,(F x)^2 ∂μ) =
      ∫θ:sphere (0:H) 1,massRead β F θ.val T ∂μ.toSphere :=by
  rw [actual_ball_angular_read μ t0 (fun x:H=>(F x)^2) (show IntegrableOn (fun x:H=>(F x)^2) (closedBall 0 T) μ from (fc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
  simp only [massRead,dim]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Nontrivial H] in
theorem uniform_soft_ray_price (β:ℕ) (bp:0<β) {R L ε:ℝ} (r1:1≤R) (r50:R≤50) (l50:50≤L)
    (ep:0<ε) (e1:ε≤1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x)
    (dc:Continuous D) (θ:H) (one:‖θ‖=1) (inward:1≤F (R • θ)):
    (β:ℝ)*(1-ε)*R≤rayRead β D θ (2*L) +
      ((((β:ℝ)*50^β)/ε)/L^(β+2))*massRead β F θ (2*L) := by
  have l0:0<L:=by linarith
  have r0:0<R:=by linarith
  have b0:=Nat.cast_nonneg (α:=ℝ) β
  have h:=actual_ray_soft_price β bp r0 (r50.trans l50) ep e1 F D hd dc θ one inward
  have p1:R≤R^β:=by simpa only [pow_one] using pow_le_pow_right₀ r1 bp
  have p50:R^β≤50^β:=pow_le_pow_left₀ r0.le r50 _
  have f1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p1 b0) (sub_nonneg.mpr e1)
  have f2:=mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p50 b0) ep.le)
      (pow_nonneg l0.le (β+2))) (massRead_nonneg β F θ (by linarith : 0≤2*L))
  nlinarith only [h,f1,f2]

/-- At fixed scale F may have any trace. The correction is the TRUE mass
of F on the finite physical ball, with the full d-dimensional decay. -/
theorem actual_soft_near_energy (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ)
    (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D) (e:sphere (0:H) 1)
    {t L ε:ℝ} (t0:0≤t) (t50:t≤50) (l50:50≤L) (ep:0<ε) (e1:ε≤1)
    (dom:∀x∈(closedBall (0:H) 1 ∪ closedBall (t • (e:H)) 1),1≤F x) :
    (β:ℝ)*μ.toSphere.real univ*(1+polarCapShare (Module.finrank ℝ H)*t)*(1-ε) ≤
      ballDirichlet μ D 0 (2*L) + ((((β:ℝ)*50^β)/ε)/L^(β+2))*(∫x in closedBall (0:H) (2*L),(F x)^2 ∂μ) :=by
  let s:=ball e (1/50:ℝ)
  let c:=(β:ℝ)*50^β/ε/L^(β+2)
  let f:=fun θ:sphere (0:H) 1=>rayRead β D θ.val (2*L)
  let g:=fun θ:sphere (0:H) 1=>massRead β F θ.val (2*L)
  let b:ℝ:=(β:ℝ)*(1-ε)
  let G:ℝ:=b*(49*t/50)
  have b0:0≤b:=mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr e1)
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have fi:Integrable f μ.toSphere:=by simpa only [integrableOn_univ] using
    (rayRead_continuous β D dc (2*L)).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have gi:Integrable g μ.toSphere:=by simpa only [integrableOn_univ] using
    (massRead_continuous β F fc (2*L)).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have ms:MeasurableSet s:=measurableSet_ball
  have ii:Integrable (s.indicator (fun _=>G)) μ.toSphere:=(integrable_const G).indicator ms
  have p (θ:sphere (0:H) 1): b+s.indicator (fun _=>G) θ ≤ f θ+c*g θ :=by
    have sn:‖(θ:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using θ.property
    by_cases h:θ∈s
    · have dd:=cap_ray_hits_second_ball sn h.le t0 t50
      have q:=uniform_soft_ray_price β bp (by linarith : 1≤1+49*t/50) (by linarith) l50 ep e1 F D hd dc θ.val sn (dom _ (Or.inr dd))
      rw [indicator_of_mem h];dsimp only [b,G,c,f,g]; linarith only [q]
    · have one:θ.val∈closedBall (0:H) 1:=Metric.sphere_subset_closedBall θ.property
      have q:=uniform_soft_ray_price β bp (le_refl 1) (by norm_num) l50 ep e1 F D hd dc θ.val sn
        (by rw [one_smul];exact dom _ (Or.inl one))
      rw [indicator_of_notMem h,add_zero]
      simpa only [mul_one] using q
  have q:=integral_mono ((integrable_const b).add ii) (fi.add (gi.const_mul c)) p
  change (∫ θ:sphere (0:H) 1,b+s.indicator (fun _=>G) θ ∂μ.toSphere)≤
    ∫ θ:sphere (0:H) 1,f θ+c*g θ ∂μ.toSphere at q
  rw [integral_add (integrable_const b) ii,integral_const,integral_indicator_const _ ms,
    integral_add fi (gi.const_mul c),integral_const_mul] at q
  change μ.toSphere.real univ * b + μ.toSphere.real s * G ≤ _ at q
  have tpos:0≤2*L:=by linarith
  rw [actual_centered_energy μ β dim D dc 0 tpos,actual_origin_mass μ β dim F fc tpos]
  simp only [zero_add]
  have z:=mul_le_mul_of_nonneg_right (polarCapShare_le μ e) (mul_nonneg b0 t0)
  dsimp only [s, f, g, G, c, b] at q z ⊢
  nlinarith only [q,z]

#print axioms actual_soft_near_energy
end KiwiLean.S0003
