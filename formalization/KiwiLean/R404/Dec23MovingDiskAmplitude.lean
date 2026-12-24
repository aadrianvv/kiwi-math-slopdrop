import KiwiLean.R404.Dec23MovingRadiusArms

/-! The sharp Euclidean one-arm amplitude, not merely its power exponent, survives
a moving Bernoulli parameter in the central spatial window. This uses the actual
finite first exit and no near-critical stability hypothesis. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Filter Real
open KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem reads_origin_disk (n:ℕ) (np:0<n) :
    EventReads (finite_boxAround 0 (2*(n+1))).toFinset {ω|EuclideanArm (n:ℝ) ω} := by
  intro ω ν he
  apply propext
  apply euclideanArm_agrees_on_finite_disk (Nat.cast_pos.mpr np)
  intro x hx
  apply he
  rw [Set.Finite.coe_toFinset]
  change siteRadius (x-0)≤2*(n+1)
  rw [sub_zero]
  have h := latticeRadius_le_twice_euclidean x
  exact_mod_cast (show (siteRadius x:ℝ)≤2*((n:ℝ)+1) by linarith only [h,hx])

/-- For *every* moving parameter sequence in the stated aperture the very same
critical Euclidean disk amplitude is the limit. No normalization is hidden in
the probabilities or in the integer observation radius. -/
theorem moving_disk_amplitude {c:ℝ}
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale (observationArea n)*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>(n:ℝ)^armExponent*(siteLaw (p n)).real {ω|EuclideanArm (n:ℝ) ω}) atTop (𝓝 c) := by
  let a(n:ℕ):=sizeObservationScale (observationArea n)*|2*(p n:ℝ)-1|
  let base(n:ℕ):=(n:ℝ)^armExponent*diskProb (n:ℝ)
  let pert(n:ℕ):=(n:ℝ)^armExponent*(siteLaw (p n)).real {ω|EuclideanArm (n:ℝ) ω}
  have baseline:Tendsto base atTop (𝓝 c):=lim.comp tendsto_natCast_atTop_atTop
  have grow:Tendsto observationArea atTop atTop:=
    tendsto_atTop_mono (fun n=>(by omega : n≤3*n).trans (three_le_area n)) tendsto_id
  have negPow:Tendsto (fun n:ℕ=>(n:ℝ)^(-(1-armExponent))) atTop (𝓝 0):=
    (tendsto_rpow_neg_atTop (by norm_num [armExponent] : 0<1-armExponent)).comp tendsto_natCast_atTop_atTop
  have ep:Tendsto (fun n=>exp (100*a n)-1) atTop (𝓝 0):=by
    have sc:Tendsto (fun n=>100*a n) atTop (𝓝 0):=by simpa only [a,mul_zero] using scale.const_mul 100
    have E:Tendsto (fun n=>exp (100*a n)) atTop (𝓝 1):=by
      rw [←Real.exp_zero]
      exact Real.continuous_exp.continuousAt.tendsto.comp sc
    simpa only [sub_self] using E.sub_const 1
  have target:Tendsto (fun n=>(exp (100*a n)-1)*base n+2*(n:ℝ)^(-(1-armExponent))) atTop (𝓝 0):=by
    simpa only [zero_mul,mul_zero,add_zero] using (ep.mul baseline).add (negPow.const_mul 2)
  have err:Tendsto (fun n=>|pert n-base n|) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ target
    filter_upwards [grow.eventually (central_cylinder_comparison 0 (by norm_num)),scale.eventually (eventually_lt_nhds zero_lt_one),
      eventually_ge_atTop (2:ℕ)] with n comp small hn
    have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    have room:=radius_area (z:=0) (l:=n) (r:=2*(n+1)) (by omega)
    have h:=comp _ _ (reads_origin_disk n (by omega)) room (p n) small.le
    norm_num only [zero_add,mul_one,Real.rpow_neg_one] at h
    let W:=(n:ℝ)^armExponent
    have W0:0≤W:=Real.rpow_nonneg np.le _
    have inv:(observationArea n:ℝ)⁻¹≤(n:ℝ)⁻¹:=
      inv_anti₀ np (by exact_mod_cast (show n≤observationArea n from (by omega : n≤3*n).trans (three_le_area n)))
    have tail:W*(n:ℝ)⁻¹=(n:ℝ)^(-(1-armExponent)):=by
      rw [show -(1-armExponent)=armExponent-1 by ring,Real.rpow_sub np,Real.rpow_one,div_eq_mul_inv]
    change |W*_-W*diskProb (n:ℝ)|≤(exp (100*a n)-1)*(W*diskProb (n:ℝ))+_
    rw [←mul_sub,abs_mul,abs_of_nonneg W0]
    have h' : |(siteLaw (p n)).real {ω|EuclideanArm (n:ℝ) ω}-diskProb (n:ℝ)|≤
        (exp (100*a n)-1)*diskProb (n:ℝ)+2*(observationArea n:ℝ)⁻¹:=by
      simpa only [a, diskProb, show (80:ℝ)+20=100 by norm_num] using h
    calc _ ≤ W*((exp (100*a n)-1)*diskProb (n:ℝ)+2*(observationArea n:ℝ)⁻¹):=
          mul_le_mul_of_nonneg_left h' W0
         _ ≤ W*((exp (100*a n)-1)*diskProb (n:ℝ)+2*(n:ℝ)⁻¹):=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left inv (by norm_num : (0:ℝ)≤2))) W0
         _ = _ := by rw [←tail];ring
  have signed:Tendsto (fun n=>pert n-base n) atTop (𝓝 0):=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr err
  have sum:=signed.add baseline
  simpa only [sub_add_cancel,zero_add] using sum

#print axioms reads_origin_disk
#print axioms moving_disk_amplitude
end KiwiLean.R404.Triangular.RecordCross
end
