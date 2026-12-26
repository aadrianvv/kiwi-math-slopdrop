import KiwiLean.R007.ExactPolynomialJointSaddle
/-! A genuinely positive limiting conditional coefficient at every pair
of finite Durfee side records gives a strictly positive *integrated*
coefficient.  Neither an integrable limit nor measurable continuum
kernels are extra hypotheses: both follow from the finite arrays,
their polynomial bound and the actual Gaussian side-weight envelope. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

theorem positive_joint_saddle (F:ℕ→ℕ→ℕ→ℝ)(f:ℝ→ℝ→ℝ)
    (pos:∀x y,0<f x y)(k:ℕ){K:ℝ}(Kp:0≤K)
    (poly:∀ᶠ n in atTop,∀d e,F n d e≤K*(1+|loc (temperature n) d|)^k*(1+|loc (temperature n) e|)^k)
    (test:∀x y:ℝ,Tendsto (fun n=>F n (indexedSide (temperature n) x)
        (indexedSide (temperature n) y)) atTop (𝓝 (f x y))):
    0<∫z:ℝ×ℝ,sideDensity z.1*(sideDensity z.2*f z.1 z.2) ∂(volume.prod volume):=by
  let h:=fun z:ℝ×ℝ=>sideDensity z.1*(sideDensity z.2*f z.1 z.2)
  have L (z:ℝ×ℝ):Tendsto (fun n=>gridPair (temperature_pos n) (F n) z) atTop (𝓝 (h z)):=
    (dequantized_pointwise temperature temperature_pos temperature_large z.1).mul
      ((dequantized_pointwise temperature temperature_pos temperature_large z.2).mul (test z.1 z.2))
  have hm:AEStronglyMeasurable h (volume.prod volume):=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(gridPair_meas _ _).aestronglyMeasurable) (ae_of_all _ L)
  have hp(z:ℝ×ℝ):0<h z:=by dsimp only[h,sideDensity];positivity [pos z.1 z.2]
  obtain ⟨C,cp,cb⟩:=side_density_global_bound temperature_pos temperature_large
  let A:=fun x:ℝ=>(C*polyFee k)*exp (-(1/16:ℝ)*x^2)
  have I:Integrable A:=(integrable_exp_neg_mul_sq (show 0<(1/16:ℝ) by norm_num)).const_mul _
  have bound(z:ℝ×ℝ):h z≤K*(A z.1*A z.2):=by
    apply le_of_tendsto (L z)
    filter_upwards [poly,cb,temperature_large.eventually_ge_atTop 1] with n hn cn h1
    let D:=fun x=>dequantized (temperature n) (temperature_pos n) x
    let v:=fun x:ℝ=>(1+|loc (temperature n) (indexedSide (temperature n) x)|)^k
    have S(x:ℝ):D x*v x≤A x:=atom_weight_domination (temperature_pos n) h1 cp.le cn k x
    have D0(x:ℝ):0≤D x:=dequantized_nonneg _ _
    have V0(x:ℝ):0≤v x:=by dsimp[v];positivity
    have A0(x:ℝ):0≤A x:=by dsimp[A,polyFee];positivity
    change D z.1*(D z.2*F n _ _)≤_
    calc _≤ D z.1*(D z.2*(K*v z.1*v z.2)):=
               mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn _ _) (D0 _)) (D0 _)
         _=K*((D z.1*v z.1)*(D z.2*v z.2)):=by ring
         _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul (S _) (S _) (mul_nonneg (D0 _) (V0 _)) (A0 _)) Kp
  have H:Integrable h (volume.prod volume):= ((I.mul_prod I).const_mul K).mono' hm
    (ae_of_all _ fun z=>by simpa only[Real.norm_of_nonneg (hp z).le] using bound z)
  apply (integral_pos_iff_support_of_nonneg (fun z=>(hp z).le) H).mpr
  rw [show Function.support h=univ by ext z;exact iff_of_true (hp z).ne' (mem_univ z)]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

#print axioms positive_joint_saddle
end KiwiLean.R007.SideCLT
