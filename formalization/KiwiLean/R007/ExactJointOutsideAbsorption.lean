import KiwiLean.R007.ExactJointRankedTop
/-! For the two-Durfee envelope, only a two-dimensional fixed
proportional neighborhood of the mode needs a real probability proof.
If either side is outside, the naked total Gibbs probability and the
normalized displacement alone absorb *all* powers, including M^3. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT PartitionSmooth
open scoped ENNReal NNReal Topology

theorem displaced_absorbs_scale {M δ:ℝ}(mp:0<M)(dp:0<δ)(i k:ℕ)(out:δ*M≤|(i:ℝ)-M*b|):
    M^k≤((1/δ)^(2*k))*(1+|loc M i|)^(2*k):=by
  have P:=sqrt_pos.mpr mp
  have X:δ*sqrt M≤|loc M i|:=by
    rw [loc,abs_div,abs_of_pos P,le_div_iff₀ P, mul_assoc,Real.mul_self_sqrt mp.le]
    exact out
  have H:sqrt M≤(1/δ)*(1+|loc M i|):=by
    rw [one_div,←div_eq_inv_mul,le_div_iff₀ dp];linarith only[X]
  have p:=pow_le_pow_left₀ P.le H (2*k)
  calc M^k=((sqrt M)^(2*k)):=by rw[pow_mul,Real.sq_sqrt mp.le]
       _≤_:=by simpa only[mul_pow] using p

theorem true_two_scale_cap (θ:ℝ)(k n:ℕ)(en:2*θ+3≤(k:ℝ))(one:1≤temperature n):
    twoSideScale θ n≤(temperature n)^k:=by
  have mp:=temperature_pos n
  have H:originalScale n^2=(temperature n)^3:=by
    rw [originalScale,mul_pow,Real.sq_sqrt mp.le];ring
  rw [twoSideScale,H,←Real.rpow_natCast,←Real.rpow_add mp]
  exact_mod_cast Real.rpow_le_rpow_of_exponent_le one en

theorem fill_global_paired_bound (θ:ℝ)(k:ℕ){A δ:ℝ}(ap:0≤A)(dp:0<δ)
    (H:∀ᶠ n in atTop,∀i j:ℕ, |(i:ℝ)-temperature n*b|<δ*temperature n →
      |(j:ℝ)-temperature n*b|<δ*temperature n →
      trueScaledPair θ n i j≤A*(1+|loc (temperature n) i|)^k*(1+|loc (temperature n) j|)^k):
    ∃l:ℕ,∃B:ℝ,0≤B ∧ JointPolynomialBound θ l B:=by
  obtain ⟨m,hm⟩:=exists_nat_ge (2*θ+3)
  let l:=k+2*m
  let V:ℝ:=(1/δ)^(2*m)
  let B:=max A V
  have vp:0≤V:=by positivity
  have bp:0≤B:=ap.trans (le_max_left ..)
  refine ⟨l,B,bp,?_⟩
  filter_upwards [H,temperature_large.eventually (eventually_ge_atTop (1:ℝ))] with n hn big
  intro i j
  let P:=fun t:ℕ=>1+|loc (temperature n) t|
  have one(t:ℕ):1≤P t:=le_add_of_nonneg_right (abs_nonneg _)
  have nn(t:ℕ):0≤P t:=zero_le_one.trans (one t)
  have wk(t:ℕ):P t^k≤P t^l:=pow_le_pow_right₀ (one t) (by dsimp only[l];omega)
  have wm(t:ℕ):P t^(2*m)≤P t^l:=pow_le_pow_right₀ (one t) (by dsimp only[l];omega)
  have z(t:ℕ):1≤P t^l:=one_le_pow₀ (one t)
  have trivial:trueScaledPair θ n i j≤(temperature n)^m:=by
    have T:=true_two_scale_cap θ m n hm big
    apply le_trans _ T
    exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (temperature_pos n).le _) (sq_nonneg _)) (show (sidePairPrice (originalTilt n) i j n).toReal≤1 from measureReal_le_one)
  have oo(t:ℕ)(o:δ*temperature n≤|(t:ℝ)-temperature n*b|):trueScaledPair θ n i j≤B*P t^l:=by
    have R:=displaced_absorbs_scale (temperature_pos n) dp t m o
    exact (trivial.trans R).trans (mul_le_mul (le_max_right ..) (wm t) (pow_nonneg (nn t) _) bp)
  change _≤B*(P i)^l*(P j)^l
  by_cases X:|(i:ℝ)-temperature n*b|<δ*temperature n
  · by_cases Y:|(j:ℝ)-temperature n*b|<δ*temperature n
    · exact (hn i j X Y).trans (mul_le_mul (mul_le_mul (le_max_left ..) (wk i) (pow_nonneg (nn i) _) bp)
        (wk j) (pow_nonneg (nn j) _) (mul_nonneg bp (pow_nonneg (nn i) _)))
    · have R:=oo j (le_of_not_gt Y)
      exact R.trans (by calc _≤(B*(P j)^l)*(P i)^l:=le_mul_of_one_le_right (mul_nonneg bp (pow_nonneg (nn j) _)) (z i)
                             _=_:=by ring)
  · exact (oo i (le_of_not_gt X)).trans (le_mul_of_one_le_right (mul_nonneg bp (pow_nonneg (nn i) _)) (z j))
#print axioms fill_global_paired_bound
end KiwiLean.R007.BlockFourier.Temperature
